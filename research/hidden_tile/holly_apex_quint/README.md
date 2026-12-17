# Five input cells and a repeated Bobbin alarm

A single fixed Rule 30 control now handles all 32 choices of
five [Bobbin](../../forward_loom_bobbin/fifo/forward_loom_bobbin_fifo.py) records followed by one
literal zero. **Seventeen inputs eventually empty. Fifteen stay
nonempty forever.** Lean proves that the same finite pattern at
site −884 occurs exactly on the first group. The initial rows share
fixed periodic exteriors and agree everywhere except five cells.

| Front to back | First | Second | Third | Fourth | Fifth |
| --- | ---: | ---: | ---: | ---: | ---: |
| Site at tick zero | 29,322 | 29,323 | 29,325 | 29,321 | 29,320 |

A low cell selects X = `01000` and a high cell selects Y = `00100`.
These are literal independent input bits. For example YYYXX sets
the first three sites high and leaves the last two low. There is
no information about the input anywhere else in the initial row.

## What the machine computes

The question sampled at visit `k` is whether the original Bobbin
queue is empty at source pop `56 + 42k`. A raw cell at site −884
answers at Rule 30 tick `70,296 + 86,027k + 2,115`. Listening for
the slightly longer pattern below removes the need to count ticks.

| First empty source pop | Inputs | First visit with a high | First alarm window starts |
| --- | ---: | ---: | ---: |
| 56 | 1 | 0 | 72,405 |
| 61 to 96 | 12 | 1 | 158,432 |
| 254, 259 or 264 | 3 | 5 | 502,540 |
| 269 | 1 | 6 | 588,567 |
| Never | 15 | None | None |

Each finite source pop count has a direct first-emptiness witness.
Nine of the other inputs enter a permanent nonempty set. Six enter
a cycle of length one or two in the source FIFO of one positions.

## How the computation reaches the sensor

1. The five cells evolve for 234 ticks. A search found a common
   surrounding pattern that maps the 32 inputs into 13 different
   moving Holly Four states. Whenever two inputs meet, their
   source emptiness answers agree at every sampled pop. No trailing
   guard is required. A certificate covers arbitrary eastern tails.
2. Eleven moving merge operations and a transfer to the stationary
   register reduce the 13 states to five cases. The first visit is at
   tick 70,296. The inputs reach phases 5, 0, 6, 1 or 4 respectively
   in the table above.
3. One repeated stationary command advances the phases. The longest
   finite path is `1 → 6 → 14 → 15 → 12 → 0 → 5`. Phase 5 stays
   there and produces the high again. The permanently live cases
   cycle through `4 → 8 → 3 → 4` without reaching 5.
4. To listen without a clock, slide the [63-sample test](../holly_apex_extra/README.md)
   along site −884. Require it at the proposed start and again
   86,027 ticks later. These 126 fixed offsets suffice from tick zero.
   The second copy rules out any accidental match during loading.
   Every success recurs forever. Missing any finite set of complete
   windows still leaves a later success.

This is a finite classifier compiled for five records. It preserves
the sampled exhaustion answers while deliberately merging different
queues. The [four-record program](../holly_apex_extra/README.md)
keeps more detail about its smaller input, including an exact queue
decoder through pop 140. Neither construction supports arbitrary
lengths. A growing physical FIFO with its own halt signal remains open.

## Verification

* [Source certificates](../../../Rule30/HiddenTileHollyApexQuintTimes.lean)
  give every first empty pop and certify all infinite cases.
* [Capture](../../../Rule30/HiddenTileHollyApexQuintCode.lean) proves all
  32 shell arrivals. [Countdown](../../../Rule30/HiddenTileHollyApexQuintMachine.lean)
  checks the merge program and its stationary transition.
* [Physical orbit](../../../Rule30/HiddenTileHollyApexQuintRun.lean) proves
  the five independent pins, returns and raw sampled bit.
  [Sliding pattern](../../../Rule30/HiddenTileHollyApexQuintAlarm.lean)
  checks all start times. The
  [`Quint.intrinsic` theorem](../../../Rule30/HiddenTileHollyApexQuintPeriod.lean)
  combines them with fixed periodic exteriors.
* [Replay](hidden_tile_holly_apex_quint.py) reconstructs the capture
  certificates. The optional longer test checks eight visits for each
  input, each on a single raw light cone with no edits.

```sh
lake build Rule30.HiddenTileHollyApexQuintPeriod
make preload_fast orbit_fast
python -m unittest discover -s tests -p 'test_hidden_tile_holly_apex_quint.py'
APEX_QUINT_FULL=1 python -m unittest discover -s tests -p 'test_hidden_tile_holly_apex_quint.py'
```
