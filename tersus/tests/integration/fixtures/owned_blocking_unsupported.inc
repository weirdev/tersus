import std::async::blocking { OwnedBlockingWork, spawnBlockingOwned };
import std::pool { SpawnPerTaskPool };

struct Work { };
impl OwnedBlockingWork<I64, I64> for Work {
    fn runOwned(self: Self, input: I64) -> I64 [{ }] [{ }] ~ { return input; };
};

pool = SpawnPerTaskPool::new();
f = spawnBlockingOwned(&pool, 7, Work { });
return 0;
