attributes #0 = { nounwind }

declare void @tersus_freestanding_start(i64, i64) noreturn

@tersus_entry_checked_flag = weak dso_local global i64 0

define void @_start() naked noreturn {
entry:
    call void asm sideeffect "movq %rsp, %rdi\0Aandq $$-16, %rsp\0Acall tersus_entry_thunk", ""()
    unreachable
}

define void @tersus_entry_thunk(i64 %sp) noreturn #0 {
entry:
    %chk = load i64, ptr @tersus_entry_checked_flag
    call void @tersus_freestanding_start(i64 %sp, i64 %chk)
    unreachable
}

define ptr @memcpy(ptr %dst, ptr %src, i64 %n) nobuiltin #0 {
entry:
    %empty = icmp eq i64 %n, 0
    br i1 %empty, label %done, label %copy
copy:
    %r = call { ptr, ptr, i64 } asm sideeffect "cld\0Arep movsb", "={rdi},={rsi},={rcx},0,1,2,~{memory},~{dirflag},~{fpsr},~{flags}"(ptr %dst, ptr %src, i64 %n)
    br label %done
done:
    ret ptr %dst
}

define ptr @memmove(ptr %dst, ptr %src, i64 %n) nobuiltin #0 {
entry:
    %empty = icmp eq i64 %n, 0
    %same = icmp eq ptr %dst, %src
    %skip = or i1 %empty, %same
    br i1 %skip, label %done, label %check
check:
    %di = ptrtoint ptr %dst to i64
    %si = ptrtoint ptr %src to i64
    %end = add i64 %si, %n
    %lt = icmp ult i64 %di, %si
    %ge = icmp uge i64 %di, %end
    %fwd = or i1 %lt, %ge
    br i1 %fwd, label %forward, label %backward
forward:
    %rf = call { ptr, ptr, i64 } asm sideeffect "cld\0Arep movsb", "={rdi},={rsi},={rcx},0,1,2,~{memory},~{dirflag},~{fpsr},~{flags}"(ptr %dst, ptr %src, i64 %n)
    br label %done
backward:
    %last = sub i64 %n, 1
    %dlast = getelementptr i8, ptr %dst, i64 %last
    %slast = getelementptr i8, ptr %src, i64 %last
    %rb = call { ptr, ptr, i64 } asm sideeffect "std\0Arep movsb\0Acld", "={rdi},={rsi},={rcx},0,1,2,~{memory},~{dirflag},~{fpsr},~{flags}"(ptr %dlast, ptr %slast, i64 %n)
    br label %done
done:
    ret ptr %dst
}

define ptr @memset(ptr %dst, i32 %c, i64 %n) nobuiltin #0 {
entry:
    %empty = icmp eq i64 %n, 0
    br i1 %empty, label %done, label %fill
fill:
    %b = and i32 %c, 255
    %r = call { ptr, i64 } asm sideeffect "cld\0Arep stosb", "={rdi},={rcx},0,{eax},1,~{memory},~{dirflag},~{fpsr},~{flags}"(ptr %dst, i32 %b, i64 %n)
    br label %done
done:
    ret ptr %dst
}

declare i64 @tersus_rt_mark_threads_started() nounwind
declare i64 @tersus_rt_mark_thread_exited() nounwind
declare i64 @tersus_linux_thread_alloc_stack() nounwind
declare i64 @tersus_linux_thread_free_stack(i64) nounwind
declare i64 @tersus_linux_thread_join(i64) nounwind
@tersus_rt_state = external global [2048 x i64], align 16

define weak dso_local void @tersus_alloc_thread_exit() nounwind #0 {
entry:
    ret void
}
define weak dso_local i64 @tersus_inproc_worker_exited(i64 %mb) nounwind #0 {
entry:
    ret i64 0
}
define weak dso_local { ptr } @__tersus_unit_e0_direct({ ptr } %pair) nounwind #0 {
entry:
    ret { ptr } %pair
}
define weak dso_local i64 @__tersus_unit_f0_oneshot() nounwind #0 {
entry:
    ret i64 -1
}
define weak dso_local i64 @__tersus_unit_e0_oneshot() nounwind #0 {
entry:
    ret i64 -1
}

define ptr @tersus_tls_cache_slot() nounwind #0 {
entry:
    %self = call i64 asm "movq %fs:0, %rax", "={rax}"()
    %slot = add i64 %self, 8
    %p = inttoptr i64 %slot to ptr
    ret ptr %p
}

define ptr @tersus_tls_io_slot() nounwind #0 {
entry:
    %self = call i64 asm "movq %fs:0, %rax", "={rax}"()
    %slot = add i64 %self, 16
    %p = inttoptr i64 %slot to ptr
    ret ptr %p
}

define internal i64 @tersus_inproc_worker_trampoline(i64 %mb) nounwind #0 {
entry:
    %p_act = getelementptr [2048 x i64], ptr @tersus_rt_state, i64 0, i64 1821
    %prev_act = atomicrmw add ptr %p_act, i64 1 acq_rel
    %io_slot = call ptr @tersus_tls_io_slot()
    store i64 %mb, ptr %io_slot, align 8
    %fn_off = add i64 %mb, 80
    %fn_ptr_p = inttoptr i64 %fn_off to ptr
    %fn_i = load i64, ptr %fn_ptr_p, align 8
    %has_fn = icmp ne i64 %fn_i, 0
    br i1 %has_fn, label %call_unit, label %done
call_unit:
    %unit_fn = inttoptr i64 %fn_i to ptr
    %rc32 = call i32 %unit_fn(i32 0, ptr null)
    %rc64 = sext i32 %rc32 to i64
    br label %finish
done:
    br label %finish
finish:
    %res = phi i64 [ %rc64, %call_unit ], [ 1, %done ]
    store i64 0, ptr %io_slot, align 8
    %prev_dec = atomicrmw sub ptr %p_act, i64 1 acq_rel
    %d_ex = call i64 @tersus_inproc_worker_exited(i64 %mb)
    ret i64 %res
}

define internal void @tersus_linux_thread_trampoline(i64 %ctrl) nounwind #0 {
entry:
    %p = inttoptr i64 %ctrl to ptr
    %p_fn = getelementptr i64, ptr %p, i64 1
    %fn = load ptr, ptr %p_fn, align 8
    %p_arg = getelementptr i64, ptr %p, i64 2
    %arg = load i64, ptr %p_arg, align 8
    %res = call i64 %fn(i64 %arg)
    call void @tersus_alloc_thread_exit()
    %p_res = getelementptr i64, ptr %p, i64 3
    store atomic i64 %res, ptr %p_res release, align 8
    ret void
}

define i64 @tersus_thread_spawn(ptr %fn, i64 %arg, i64 %mode) nounwind #0 {
entry:
    %is_linux = icmp eq i64 %mode, 0
    %is_auto = icmp eq i64 %mode, -1
    %is_inproc = icmp eq i64 %mode, 2
    %use_linux0 = or i1 %is_linux, %is_auto
    %use_linux = or i1 %use_linux0, %is_inproc
    br i1 %use_linux, label %do_linux, label %fail
do_linux:
    %ctrl = call i64 @tersus_linux_thread_alloc_stack()
    %ok = icmp ne i64 %ctrl, 0
    br i1 %ok, label %launch, label %fail
launch:
    %dm = call i64 @tersus_rt_mark_threads_started()
    %actual_fn = select i1 %is_inproc, ptr @tersus_inproc_worker_trampoline, ptr %fn
    %p = inttoptr i64 %ctrl to ptr
    %p_fn = getelementptr i64, ptr %p, i64 1
    store ptr %actual_fn, ptr %p_fn, align 8
    %p_arg = getelementptr i64, ptr %p, i64 2
    store i64 %arg, ptr %p_arg, align 8
    %sp0 = sub i64 %ctrl, 16
    %sp_ptr = inttoptr i64 %sp0 to ptr
    store ptr @tersus_linux_thread_trampoline, ptr %sp_ptr, align 8
    %sp_arg = getelementptr i64, ptr %sp_ptr, i64 1
    store i64 %ctrl, ptr %sp_arg, align 8
    %tls = add i64 %ctrl, 48
    %tid = call i64 asm sideeffect "syscall\0Atestq %rax, %rax\0Ajnz 1f\0Axorl %ebp, %ebp\0Apopq %rax\0Apopq %rdi\0Acall *%rax\0Axorl %edi, %edi\0Amovl $$60, %eax\0Asyscall\0Aud2\0A1:", "={rax},{rax},{rdi},{rsi},{rdx},{r10},{r8},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}"(i64 56, i64 2952960, i64 %sp0, i64 0, i64 %ctrl, i64 %tls)
    %bad = icmp slt i64 %tid, 0
    br i1 %bad, label %clone_failed, label %done
clone_failed:
    %de = call i64 @tersus_rt_mark_thread_exited()
    %df = call i64 @tersus_linux_thread_free_stack(i64 %ctrl)
    ret i64 0
done:
    ret i64 %ctrl
fail:
    ret i64 0
}

define i64 @tersus_thread_join(i64 %handle, i64 %mode) nounwind #0 {
entry:
    %is_e0 = icmp eq i64 %mode, 10
    br i1 %is_e0, label %do_e0, label %chk_f0
do_e0:
    %e0_ok = icmp ne i64 %handle, 0
    br i1 %e0_ok, label %run_e0, label %zero
run_e0:
    %slot = inttoptr i64 %handle to ptr
    %old_box = load { ptr }, ptr %slot, align 8
    %new_box = call { ptr } @__tersus_unit_e0_direct({ ptr } %old_box)
    store { ptr } %new_box, ptr %slot, align 8
    ret i64 0
chk_f0:
    %is_f0 = icmp eq i64 %mode, 11
    %is_e0_one = icmp eq i64 %mode, 12
    %is_one = or i1 %is_f0, %is_e0_one
    br i1 %is_one, label %do_oneshot, label %chk_linux
do_oneshot:
    %one_ok = icmp ne i64 %handle, 0
    br i1 %one_ok, label %call_oneshot, label %fail_oneshot
fail_oneshot:
    ret i64 -1
call_oneshot:
    %p_act = getelementptr [2048 x i64], ptr @tersus_rt_state, i64 0, i64 1821
    %prev_a = atomicrmw add ptr %p_act, i64 1 acq_rel
    %io_slot = call ptr @tersus_tls_io_slot()
    %old_io = load i64, ptr %io_slot, align 8
    store i64 %handle, ptr %io_slot, align 8
    br i1 %is_f0, label %run_f0_one, label %run_e0_one
run_f0_one:
    %fr = call i64 @__tersus_unit_f0_oneshot()
    br label %done_oneshot
run_e0_one:
    %er2 = call i64 @__tersus_unit_e0_oneshot()
    br label %done_oneshot
done_oneshot:
    %one_rc = phi i64 [ %fr, %run_f0_one ], [ %er2, %run_e0_one ]
    store i64 %old_io, ptr %io_slot, align 8
    %prev_d = atomicrmw sub ptr %p_act, i64 1 acq_rel
    ret i64 %one_rc
chk_linux:
    %is_linux = icmp eq i64 %mode, 0
    %is_auto = icmp eq i64 %mode, -1
    %is_inproc = icmp eq i64 %mode, 2
    %use_linux0 = or i1 %is_linux, %is_auto
    %use_linux = or i1 %use_linux0, %is_inproc
    %ok = icmp ne i64 %handle, 0
    %go = and i1 %use_linux, %ok
    br i1 %go, label %do_join, label %zero
do_join:
    %r = call i64 @tersus_linux_thread_join(i64 %handle)
    ret i64 %r
zero:
    ret i64 0
}
