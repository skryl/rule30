# A distant pair supplies all sixteen two-input truth tables

Use the [autonomous register](TWIN_GATED_WEST_EIGHT_LOGIC_LATCH.md)
with the fixed controller **2720023636363636** and eastern word

~~~text
805041854 + 2^1079 d + 2^1084 e.
~~~

The two literal operands are the only variable sites. At register
boundary n observe site 3−16n at tick 128n. This site always carries
the previous answer into the next cycle.

The [first two distant operations](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchDual.lean)
load NOT d, then compute d AND (NOT e). The same orbit next gives
a [serial half adder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchAdder.lean).
At boundary 49 the register contains d AND e. At boundary 52 it
contains d XOR e, and at 53 the complement of this sum.

More generally, let the truth table index be an integer m from
0 through 15. Bit 2d+e of m is the requested output. Lean
[verifies these dates](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchTable.lean)
for all sixteen tables on the same family of four launches.

| m | Boundary | m | Boundary |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 8 | 49 |
| 1 | 75 | 9 | 53 |
| 2 | 58 | 10 | 67 |
| 3 | 47 | 11 | 100 |
| 4 | 48 | 12 | 57 |
| 5 | 65 | 13 | 59 |
| 6 | 52 | 14 | 87 |
| 7 | 141 | 15 | 3 |

The observation date is an external choice. This gives no physical
instruction to select a table or route its answer, and no halt
detector. No change is made to the launched orbit.

## Independent replay

From the project root with the native runner built, execute

~~~sh
python3 - <<'PY'
from itertools import product
from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_logic_latch as latch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

dates = (1, 75, 58, 47, 48, 65, 52, 141, 49, 53, 67, 100, 57, 59, 87, 3)
west = latch.logic.prefix(latch.CYCLE, 144*max(dates)+17)[0]
queries = [(128*k, 3-16*k, 1) for k in sorted(dates)]
for engine in ('avx512', 'avx2'):
    for d, e in product(range(2), repeat=2):
        w = 805041854 + (d << 1079) + (e << 1084)
        x = Row(west[::-1] + bin(w)[2:][::-1], -len(west))
        backend, results = sample(x, queries, engine)
        table = dict(zip(sorted(dates), results))
        assert all(int(table[k]) == (m >> (2*d+e)) & 1 for m, k in enumerate(dates))
    print(backend, 'verified all 16 truth tables')
PY
~~~
