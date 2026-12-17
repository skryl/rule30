# The exact price of the fast Canal repair

The [Climb strip](../climb/README.md) can add **three 41-cell links every
16 ticks** for any chosen finite number of rounds. Can the same row
keep doing that forever? **No, if its eastern tail is periodic.**
The prepared part has to grow with the number of rounds.

This limit concerns the exact 93-cell Climb header. Slower repairs,
other headers, and a return channel that works without a complete
strip remain separate questions.

## Count the sites

Begin with the phase-zero Canal through site 0. Allow a patch on
sites 1 through W. From W+1 onward repeat a fixed p-bit word.
Require n rounds of Climb, with the header at sites 123n+1 through
123n+93 on tick 16n. The [earlier stages](../../../Rule30/CanalClimbFace.lean)
then follow automatically.

* With an all-zero east, **W ≥ 107n+93** is necessary and sufficient.
* For every positive period, **W+p ≥ 107n+82**. The period need
  not be minimal. The bound counts a copy of the eastern word once.
* With the exterior fixed, the entire installation is unique through
  the nominal width 107n+93 if the source beyond it is fixed. The
  shortest patch drops exactly the suffix already equal to the source.

| Rounds | Fresh links | Tick | Minimum W on zeros | W on a chosen 286-cell period |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 6 | 32 | 307 | 10 |
| 3 | 9 | 48 | 414 | 117 |
| 10 | 30 | 160 | 1,163 | 866 |
| 40 | 120 | 640 | 4,373 | 4,076 |

The last column uses a **different** eastern word for each row.
Each example attains the general bound with equality. Lean verifies
the first example and the general lower bound. The other three
periodic examples are native replays. These examples compare installation costs. They do not supply
a live command or choose when to stop building.

## Why no last-minute extension is possible

[Locality](../../../Rule30/CanalClimbHorizon.lean) preserves the eastern
period from W+1+t on tick t. On zeros the last header cell, a one,
cannot be in that untouched region. Subtract the elapsed 16n ticks
from its address 123n+93 to get the exact required width.

For a general period p, compare the last header bits to the bits
p places farther west. There is a mismatch in the **last twelve**
comparisons. Eleven can agree at p=286. The
[suffix proof](../../../Rule30/CanalClimbMargin.lean) checks shifts 1 through
625. Once the shift is at least 93, the earlier bits are in the
533-period Canal, so these cases cover every positive shift.
The western copy of the mismatch must lie before W+1+16n, which gives
the stated lower bound. The [period-286 example](../../../Rule30/CanalClimbTight.lean)
shows the constant cannot be increased.

There is also a [test for any fixed eastern source](../../../Rule30/CanalClimbCut.lean),
even a nonperiodic one. Evolve the source by itself. Check the required
target for agreement from W+1+16n through 123n+93. Agreement is necessary
by the light cone and sufficient by fitting the cells west of this
overlap using the one-step inverse. Two purported solutions agreeing
beyond 107n+93 would have a rightmost disagreement. That disagreement
would move one site east per tick and would still lie inside the
required target, which is impossible.

## Reproduce

```sh
lake build Rule30.CanalClimbTight
make orbit_fast
python3 -m research canal_climb_cut 3 01101001
python3 -m research canal_climb_cut 2 --tight
python3 -m unittest discover -s tests -p test_canal_climb_cut.py
```

The first command-line example trims the patch from 414 to 410
cells. The second constructs the period-286 witness by reversing
32 updates on a ring. The program checks each intermediate header
with the ordinary Rule 30 runner and shows exactly which bit fails
when the patch is shortened by one more cell.
