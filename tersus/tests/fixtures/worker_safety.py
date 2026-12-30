"""Run the real worker loop against short-lived, isolated fake workers."""
import os
from pathlib import Path
import runpy
import select
import signal
import socket
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve()


def worker(mode):
    assert os.getpid() == os.getpgrp() == os.getsid(0)
    plan = sys.stdin.read()
    if mode == 'cli':
        assert plan in ('integration::first\n', 'integration::second\n')
    else:
        assert plan == 'first\nsecond\n'
    if mode == 'valid':
        time.sleep(.65)
        print('F 12 4\nfirst\na\nb!', end='', flush=True)
        time.sleep(.65)
        print('P 0 0\nsecond', flush=True)
    elif mode in ('wrong', 'partial'):
        for _ in range(30):
            print('P 0 0\nsecond' if mode == 'wrong' else 'F 0 9000\nfirst', flush=True)
            time.sleep(.05)
    elif mode in ('nested', 'inner'):
        os.environ['TERSUS_INTEGRATION_WORKER_ACTIVE'] = '1'
        alloc = runpy.run_path(str(HERE.parents[1] / 'integration/alloc_attribution.py'))
        alloc['run']([sys.executable, HERE, 'descendant'], timeout=.5 if mode == 'inner' else 5)
    else:
        # Only the descendant retains this socket. EOF tests death without
        # looking up (or signalling) any potentially recycled PID.
        with socket.socket(socket.AF_UNIX) as sock:
            sock.connect(os.environ['TEST_WORKER_SOCKET'])
            subprocess.Popen(['/bin/sleep', '6'], pass_fds=(sock.fileno(),))
            sock.sendall(b'!')
        if mode == 'crash':
            os.kill(os.getpid(), signal.SIGKILL)
        if mode in ('interrupt', 'cli'):
            time.sleep(6)


def exercise(binary, tmp):
    with socket.socket(socket.AF_UNIX) as server:
        path = str(tmp / 'watch')
        server.bind(path)
        server.listen()
        server.settimeout(4)
        for mode, expected in [('crash', 'crash'), ('exit', 'ok'), ('interrupt', None),
                               ('nested', 'timeout'), ('inner', 'crash'), ('wrong', 'timeout'),
                               ('partial', 'timeout'), ('valid', 'ok')]:
            with subprocess.Popen([binary, HERE, mode], cwd=tmp, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, text=True,
                                  env=dict(os.environ, TEST_WORKER_SOCKET=path)) as supervisor:
                if mode in ('crash', 'exit', 'interrupt', 'nested', 'inner'):
                    with server.accept()[0] as child:
                        child.settimeout(3)
                        assert child.recv(1) == b'!', mode
                        if mode == 'interrupt':
                            supervisor.kill()
                        assert child.recv(1) == b'', mode
                out, err = supervisor.communicate(timeout=5)
                if expected is None:
                    assert supervisor.returncode == -signal.SIGKILL
                else:
                    assert (supervisor.returncode, out) == (0, expected), (mode, out, err)


def exercise_cli(compiler, cache, tmp):
    # Substitute only the integration bridge. The CLI, intermediate `run`,
    # supervisor and both private worker groups use their production paths.
    for directory in ('bootstrap', 'lib', 'tools', 'compiler'):
        (tmp / directory).symlink_to(HERE.parents[2] / directory)
    (tmp / 'scripts').mkdir()
    (tmp / 'scripts/integration_worker.py').symlink_to(HERE)
    env = dict(os.environ, TEST_WORKER_SOCKET=str(tmp / 'watch'))
    env.pop('TERSUS_INTEGRATION_WORKER_ACTIVE', None)
    cmd = [compiler, '--repo-root', tmp, '--cache-dir', cache, 'test', '-j', '2', '--integration']
    with socket.socket(socket.AF_UNIX) as server:
        server.bind(env['TEST_WORKER_SOCKET'])
        server.listen()
        with subprocess.Popen(cmd, cwd=tmp, env=env, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE) as cli:
            def ready():
                assert server in select.select([server, cli.stdout], [], [], 300)[0], cli.poll()
                sock = server.accept()[0]
                sock.settimeout(3)
                assert sock.recv(1) == b'!'
                return sock

            with ready() as first, ready() as second:
                cli.kill()  # Kill only the original CLI, not its process group.
                assert cli.wait(timeout=3) == -signal.SIGKILL
                assert first.recv(1) == second.recv(1) == b''
                # The intermediate compiler and driver also inherited stdout.
                assert select.select([cli.stdout], [], [], 3)[0]
                cli.communicate(timeout=3)


if __name__ == '__main__':
    if sys.argv[-1] == '--list':
        print('integration::first', 'integration::second', sep='\n')
    elif sys.argv[-1] == '--batch':
        worker('cli')
    elif sys.argv[1] == '--cli':
        with tempfile.TemporaryDirectory() as directory:
            exercise_cli(Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve(), Path(directory))
    elif sys.argv[1] == 'descendant':
        with socket.socket(socket.AF_UNIX) as sock:
            sock.connect(os.environ['TEST_WORKER_SOCKET'])
            sock.sendall(b'!')
            time.sleep(6)
    elif sys.argv[1] == '--test':
        with tempfile.TemporaryDirectory() as directory:
            exercise(Path(sys.argv[2]).resolve(), Path(directory))
    else:
        worker(sys.argv[1])
