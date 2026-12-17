# A newborn tap controls a real 01 alarm

On one Rule 30 orbit, an AND computed at a newly appended symbol's raw
cell decides a stationary 01 alarm. A single-cell change at that moment
reverses the alarm. The same change reaches the later head observation.
By then a change at the head alone cannot trigger the detector on the
growing input. The alarm makes its decision **at birth**.

This is a four-input construction for the five fixed binary appendants
`10000, 00100, 01000, 0, 00110`. It separates three questions about a
cell. Can it change a later scheduled head? Can it change the actual
alarm? Can the physical system choose the next launch without a reader?
Here the first two have affirmative answers at birth. The third remains
open.

## Exact run

Load the binary source word `ab0` at phase zero. The table numbers
commands from zero. A launch is the row immediately before its command,
including the final empty launch.

| Input | First empty command | Tick of empty launch | Physical first 01 at sites 0 and 1 |
| --- | ---: | ---: | ---: |
| 00 | 3 | 5,376 | 33,844,133 |
| 01 | 14 | 20,965,632 | 33,844,133 |
| 10 | 9 | 649,984 | 33,844,133 |
| 11 | never | never | never |

The [simulation](../../../Rule30/BobbinPinSimulation.lean) and
[main result](../../../Rule30/BobbinPinResult.lean) use the same
prepared row and a fixed detector at every tick. The binary clock reader
recovers every command and its complete tape on the indicated launches.
The reader uses the queue to calculate the next delay. Ordinary evolution
and the alarm need no reader intervention.

## Follow the physical cells

The [encoder](../../../Rule30/BobbinPinInstall.lean) has a fixed periodic
western wall, a patch at sites 1 through 10,583,633 and blanks farther
east. Its construction fits a fixed header and a two-input stage using
the triangular Rule 30 inverse. This is a prepared input code. It uses
a fixed date and places both operands before the gate. It uses no source
trajectory or Boolean answer as a supplied input.

By tick 131,327 the **entire row** varies only at sites 10,714,932 and
10,714,933 across the four runs. All sites in the next table started
blank. The [cell theorem](../../../Rule30/BobbinPinCells.lean) gives
their exact values.

| Tick | Site | Raw value |
| ---: | ---: | --- |
| 131,327 | 10,714,931 | 1 |
| 131,327 | 10,714,932 | NOT a |
| 131,327 | 10,714,933 | NOT b |
| 131,328 | 10,714,932 | a AND b |
| 131,330 | 10,714,930 | a AND b |

The local rule at the fourth entry computes
`1 XOR ((NOT a) OR (NOT b))`. Two updates later the same value reaches
the input of a [stationary receiver](../../../Rule30/BobbinPinSensor.lean).
The receiver sends a report for zero and stays silent for one.

Both literal operands matter. On a diagnostic copy, changing either
operand at 131,327 reproduces the entire subsequent orbit of the
corresponding alternative input. At 131,328 changing just the output
cell reverses the alarm on every input. The [isolation theorem](../../../Rule30/BobbinPinRay.lean)
even permits replacing every cell strictly east of that output at that
instant. The alarm depends on the output provided the west is intact.

## The two roles of the newborn cell

Only inputs **10 and 11** append `P = 10000` in command zero. In both,
launch one occurs at tick 131,328 and the source queue reads `b0 P`.
The first bit of P has offset two. Its rank is `1 + 1 + 2 = 4`.
The [clock proof](../../../Rule30/BobbinPinClock.lean) identifies that
rank with moving site −9. Physical site `i` in the moving frame is
`i + tick + 10583613` on the installed row. At that launch the rank-four
cell is exactly the AND output.

The same rank supplies the raw head at launch three. Its
[coordinates and polarity](../../../Rule30/BobbinPinLaunch.lean) follow.

| Input | Raw birth | Tick of head | Site of head | Raw head | Decoded head |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 | 0 | 135,936 | 10,719,540 | 1 | 1 |
| 11 | 1 | 4,722,432 | 15,306,036 | 0 | 1 |

The physical cell is coded. Both source runs append the same high. The raw
value at birth is `b`, and the raw value at the head is its complement.
The [one-cell change at birth](../../../Rule30/BobbinPinVeto.lean)
also flips the later raw head on the original dates and excludes every
parse with the original high there. A changed trajectory need not parse
as a valid alternative computation. A separate [source check](../../../Rule30/BobbinPinSource.lean)
on 11 replaces just the first P bit by zero at command one. That
substitution yields first exhaustion at command 19.

## Where the growing queue loses control

On 11 the queue reaches `10000` at phase four at command 14. The
[descendant construction](../seam/README.md) applies from that point.
Arbitrarily many distinct highs on a single late launch each have a raw
cell whose flip changes its later scheduled head. The [simultaneous
readback proof](../../../Rule30/BobbinPinWindows.lean) also shows that
these changes leave the physical alarm silent.

There is a precise [cutoff](../../../Rule30/BobbinPinLock.lean). Starting
at tick 131,372, even arbitrary changes strictly east of site 10,714,910
at every tick cannot start an alarm on 11. In particular a flip at the
later phase-three head is already too late. From launch 14 onward, every
pending tap except possibly the last eleven lies in this insulated
region. This [geometric bound](../../../Rule30/BobbinPinEast.lean)
concerns the specified installation. The proof establishes direct
physical control at one newborn cell and unbounded decoded growth on the
same orbit. Autonomous control by the growing population remains open.

## Reproduce

Run from the repository root.

```sh
python3 -m research.bobbin.pin.bobbin_pin
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_pin.py' -v
lake build Rule30.BobbinPinResult
```

The [replay](bobbin_pin.py) evolves the eastern 34-cell projection in
the moving frame. Each new bit needs itself and two neighbors to the east,
so that projection closes against the blank exterior. The code uses a
checked finite period to recover the initial projection and runs forward
to the receiver. The [tests](../../../tests/python/bobbin/test_bobbin_pin.py)
also evolve the original and flipped projections to both later head dates.
The western detector chain, its first-hit guarantee and the unbounded
claims are covered by Lean. The replay reports the detector timing
separately from its simulated contact.
