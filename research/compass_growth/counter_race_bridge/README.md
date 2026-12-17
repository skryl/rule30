# The same Y wave times a comparison and its entire remainder

For arbitrary **0 ≤ X ≤ Y**, a split Rule 30 input tests equality.
The row below one inlet depends only on X and the row from the
inlet eastward only on Y, at a common padded length. On equality
a 65-cell pattern at sites −64 through 0 fires once. On strict
inequality the pattern never appears there.

The physical Y wave has a second use. After X empties, the reader
moves east and keeps reading that wave for every remaining Y debit
and every INC X. It reaches the end with **X equal to the original
Y−X**. The same observer then grows both counters in alternation,
adding one unit at every return.

A second legal history differs at just one cell at the handoff.
Changing that cell can take a stop into the entire positive
continuation for any prescribed difference, using the unchanged
reader state and the actual remaining wave.

## Ordinary table

Both debits subtract one only on success. Start at START.

| PC | Instruction | Positive or unconditional successor | Zero successor |
|---|---|---|---|
| START | DEC X | PAIR | LAST |
| PAIR | DEC Y | START | STOP |
| LAST | DEC Y | PAY | STOP |
| PAY | INC X | COLLECT | |
| COLLECT | DEC Y | PAY | X |
| X | DEC X | GIVE_Y | MORE_Y |
| GIVE_Y | INC Y | X | |
| MORE_Y | INC Y | Y | |
| Y | DEC Y | GIVE_X | MORE_X |
| GIVE_X | INC X | Y | |
| MORE_X | INC X | X | |
| STOP | HALT | | |

## Independent fields

Fix m and choose X,Y ≤ m. Each operand occupies m padded unary
slots. The bit encoding with separator has length 3m+1. All rows
in the family have the same finite interval, the same period-143
western tail and the same blank eastern tail. The split itself
is proved even off the X ≤ Y promise.

The lower field uses the [Relay](../counter_race_relay/README.md)
receiver with g = ⌊(880m+24)/35⌋ complementary pairs. Write

    D = 22m + 6
    P = 25,897 + 49,464g + D
    T = 858X + 1.

Only X and the padding budget enter the lower inverse. At tick T
the west of P is the idle receiver with a blank strip of width
2D. The neighboring upper input is a translated copy of the
[Race](../counter_race/README.md) wave for 3Y+1, aged by
288 ticks. It knows only Y and the padding budget.

At tick 858i, START reads the XOR of sites P−4 and P−3.
Earlier visits see 1. A blank pair in the launch strip forces
the XOR to 0 at i=X. Each prior PAIR reads 0 at P one tick
later. At T, LAST reads the first actual Y-zero test after X
is empty. On equality it sees 1 and STOP is reached at T+1.

## Two speeds on the same signal

On the positive remainder q = Y−X, the observer now moves east
one site each tick. The read pairs for 0 ≤ i < q are

| Read | Tick | Site | Value |
|---|---|---|---|
| LAST or COLLECT | T+286i | P+286i | 0 |
| PAY | T+286i+1 | P+286i+1 | 1 |

The final COLLECT at i=q sees 1. The X transfer starts on the
following tick with q units. These samples lie on the single
ray site−time = P−T. The initial stationary test uses 858 ticks
per unit because the Y wave moves half a site west per tick.
At the moving reader the relative speed triples. The proof uses
the finite wave masks, including the final three-cell write.

The reader started with two pebbles at P. It carried the right
one during all moving debits and credits. The physical duration
has therefore left a gap of 286q between the pebbles. Every new
transfer walks between them at one site per tick. The reader
detects zero by coincidence with the target pebble. A bonus
increment carries that pebble another 286 sites before reversing.
Each displacement, coincidence and carry is local. The observer
has a finite countdown of at most 856 ticks. Its positions
supply external unbounded storage.

For X=3 and Y=7 the handoff at 2,575 sees 0. Four successful
Y debits and credits later, the zero at 3,719 is 1,144 sites
farther east. The X transfer starts at 3,720 and the following
pass starts at 5,151 with five units in Y.

## Alarm and causal test

The [protected flight](../../watch_head_canal/sluice/README.md) carries the
actual LAST bit west across the blank strip. At T+D it reaches
the pin. The sole possible detector event occurs at

    T + D + 82,472 + 164,529g.

During transit any replacement strictly east of the moving
sample on every tick preserves this alarm behavior. Such changes
may destroy the residual-wave computation, which travels east.

For X < Y the alternate western field encodes a tie, keeping
the exact same upper Y field. It is a separate encoding of the
source input (X,X) with unused positive remainder in the east.
Its lower inverse can differ at many initial sites. At T both
reader states coincide and **the entire launch rows agree off
P**. A single edit there selects the other legal continuation.
The altered stop-to-growth execution reads all Y−X units,
changes every subsequent transfer length accordingly and keeps
the detector silent forever. The reverse edit produces a stop
and one report. This mechanism uses no manually supplied suffix
or subsequent edits.

## Verification

Import `Rule30.CompassGrowthCounterRaceBridgeResult` and open
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge`.

| Theorems | Scope |
|---|---|
| `disjoint`, `footprint` | Independent fields and common padded interval |
| `gate`, `pair`, `sample`, `pay` | All ordinary stationary and moving reads |
| `valid`, `installed`, `At.advance`, `realizes`, `event` | Source simulation, positive lags and every detector tick |
| `spending`, `continuing`, `growing` | The same reader visits every debit and growing return |
| `speed`, `local_only`, `Follows.timing` | Local motion, pebble transport and intermediate ticks |
| `common`, `interchange`, `fork`, `redirect` | One-bit legal exchange through every subsequent leg |
| `flight_exact`, `protectedFlight` | Robust detector channel, including the edited histories |

```sh
lake build Rule30.CompassGrowthCounterRaceBridgeResult
python -m unittest discover -s tests -p 'test_compass_growth_counter_race_bridge.py'
python -m research compass_growth_counter_race_bridge 3 7 --legs 14
python -m research compass_growth_counter_race_bridge 3 7 --companion
python -m research compass_growth_counter_race_bridge 3 7 --companion --flip
python -m research compass_growth_counter_race_bridge 0 3 --budget 0 --full
```

The quick replay evolves every ray needed for the reader and the
west flight. Full mode also checks every detector tick through 24
ticks beyond the report. Its cost increases rapidly with m. The
physical theorem `valid` needs only X ≤ m and X ≤ Y. The uniform
encoded-width bound additionally needs Y ≤ m. Using budget zero
at X=0 keeps the full replay practical even with a longer Y field.
The full direct test at Y=3 gives silence or a single report at
82,479 after the flip.

**Limits.** The alarm reflects the test at T. It does not depend
on later growth. Later growth relies on external pebbles, with no
writes to Rule 30. The proof does not establish behavior for X > Y,
a general instruction compiler, or universality.
