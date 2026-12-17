# Harbor — a fixed alarm for the first Bobbin pop

Harbor separates a real empty launch from convincing imitations on a live
trajectory, for **one specified command**. The alarm is the horizontal word
`0101101010101` at x328…340, tested at every tick. It needs no timer, moving
coordinates, queue decoder or intervention.

## Exact scope

Take any finite word `u` over X and Y. Expand X into `01000`, Y into
`00100`, then append a single zero. Every input starts low. Use Bobbin's
five cyclic appendants `10000, 00100, 01000, 0, 00110`.

* For every such `u` and every natural tick `t`, the alarm fires iff
  `t = 3380` and the queue is empty **immediately after command one**.
  Equivalently, the raw external reader admits no further move at strobe 3.
* For every `n ≥ 0` and `u = Yⁿ`, the alarm ever fires iff the source
  ever empties. Only `n = 0` empties. For every positive `n`, the source
  returns to the same tape and phase after each five commands.
* The physical encoder has exactly **three** rows. It selects the suffix
  from the first record or absence of records. All longer inputs with
  the same first record share one board. Full raw Queue decoding still
  takes the launch age of the full word externally. The stationary detector
  does not take that age. This is a first-pop circuit with a restricted
  all-time corollary, not storage for unbounded inputs.
* For example `X0` first empties after 12 commands. This detector stays
  quiet on that entire orbit. A detector for arbitrary exhaustion remains
  open.

## Physical circuit

The left half-line carries the 137-site steering background. Its front
begins at x0 with marker `0xaa9c7f2a`. The ten bits from x32 encode 992.
The suffix begins at x42 with the integer below, low bit first and zero to
the east. The entry for `Y` differs from the terminator at x42 alone.

| First record | Suffix | x812, x810 at tick 768 | x340 at tick 3380 |
| --- | --- | --- | --- |
| none | `0x161dc2988` | 00 | 1 |
| X | `0x161dc298d` | 11 | 0 |
| Y | `0x161dc2989` | 01 | 0 |

All three boards carry the same 21-bit Bobbin header at x310…330 on
tick 255. The moving clock has period 256 and origin x54. The first raw
command costs exactly three strobes. Ranks 4 and 5 of its successor are
at x812 and x810 then, 470 or more sites east of the stationary detector.
The NOR of those two generated bits arrives at x340. Its complement
appears one site farther west on the next tick.

Across all three inputs and all four possible replacements of the two
bits at tick 768, the 12-bit prefix at x328…339 occurs **exactly once**,
at tick 3380. The following bit equals NOR of the actual replacement
values. These 12 histories include the three ordinary runs with no edits.
The interventions are causal diagnostics only. A packed checker covers
the first 3850 ticks. The steering front then permanently covers the prefix
region, and no rotation of its period contains the stamp.

## Why an anchor matters

On the live Y board the same two moving sites are both low already at
tick 512. More strongly, for every natural `n,t` the complete moving
half-line from coordinate 42 onwards on the live board at
`t + 8192(2n+1)` equals the corresponding half-line of the terminator
board at tick `t`. Take `n = 71` to align both 11 and 13 phases. The
live run never raises the stationary alarm. The steering field and the
fixed observation coordinates lie outside the repeated moving movie.
This avoids the collision for the first pop only.

## Check

Import `Rule30.WatchHeadCanalHarborGhost`. Under
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor`,
`loaded`, `positions`, `command` and `physical` link the clock to the
successor. `joint`, `west`, `exact` and `alarm` verify the stationary result.
`restricted`, `misses` and `samePhase` give the scope and collision checks.

```sh
make orbit_fast
python -m research watch_head_canal_harbor
python -m unittest discover -s tests -p test_watch_head_canal_harbor.py
```
