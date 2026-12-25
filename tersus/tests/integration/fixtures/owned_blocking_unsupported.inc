import std::async::blocking { OwnedBlockingWork, spawnBlockingOwned };
import std::pool { SpawnPerTaskPool };

struct Work { };
impl OwnedBlockingWork<Int, Int> for Work {
    fn runOwned(self: Self, input: Int) -> Int [{ }] [{ }] ~ { return input; };
};

pool = SpawnPerTaskPool::new();
f = spawnBlockingOwned(&pool, 7, Work { });
return 0;
