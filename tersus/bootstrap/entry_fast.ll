declare void @tersus_freestanding_start(i64, i64) noreturn

define void @_start() naked noreturn {
entry:
    call void asm sideeffect "movq %rsp, %rdi\0Aandq $$-16, %rsp\0Acall tersus_entry_thunk", ""()
    unreachable
}

define void @tersus_entry_thunk(i64 %sp) noreturn {
entry:
    call void @tersus_freestanding_start(i64 %sp, i64 0)
    unreachable
}

define ptr @memcpy(ptr %dst, ptr %src, i64 %n) nobuiltin {
entry:
    %empty = icmp eq i64 %n, 0
    br i1 %empty, label %done, label %copy
copy:
    %r = call { ptr, ptr, i64 } asm sideeffect "cld\0Arep movsb", "={rdi},={rsi},={rcx},0,1,2,~{memory},~{dirflag},~{fpsr},~{flags}"(ptr %dst, ptr %src, i64 %n)
    br label %done
done:
    ret ptr %dst
}

define ptr @memmove(ptr %dst, ptr %src, i64 %n) nobuiltin {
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

define ptr @memset(ptr %dst, i32 %c, i64 %n) nobuiltin {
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
