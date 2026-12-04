#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/resource.h>
#include <unistd.h>

int main(int argc, char **argv, char **envp) {
    struct rlimit limits;
    if (getrlimit(RLIMIT_STACK, &limits) != 0) return 1;
    printf("%ld %llu %llu\n", (long)getpid(),
           (unsigned long long)limits.rlim_cur, (unsigned long long)limits.rlim_max);
    for (int i = 0; i < argc; ++i) {
        fwrite(argv[i], 1, strlen(argv[i]) + 1, stdout);
    }
    for (; *envp; ++envp) {
        fwrite(*envp, 1, strlen(*envp) + 1, stdout);
    }
    if (fcntl(9, F_GETFD) != -1 || errno != EBADF) return 2;
    if (fcntl(8, F_GETFD) != 0) return 3;
    char buf[4];
    if (fread(buf, 1, sizeof(buf), stdin) != sizeof(buf)) return 4;
    if (memcmp(buf, "i\0n\n", sizeof(buf)) != 0) return 5;
    fputs("target stderr\n", stderr);
    return 23;
}
