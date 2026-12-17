# Six Rule 30 sites and a returning five-rule test

One fixed input grows an unbounded FIFO under a current-row reader.
A second input differs at a single site and gives a stationary
alarm. The [main proof](../../../Rule30/BobbinLoopResult.lean)
connects the two outcomes to the original five cyclic tag rules
`10000, 00100, 01000, 0, 00110`. The controller is the same
[stationary return](../../hidden_tile/holly_four_station/README.md)
on both rows. Its rules and clock never change.

This extends [the earlier active-word test](../orbit/README.md).
Here a bit of the most recent Y itself selects the alarm. The same
six adjacent sites show where a Z becomes a Y, how that Y overlaps
the next X and when the last bit of the local Y matters.

## Source behavior

Write Y = `00100`, K = `00101`, P = `10000`, Z = `00110` and
X = `01000`. Start with `0000 Y P` or `0000 K P`, ignoring
spaces. The four initial zeros advance the phase to 4. Each
sweep reads the word then present, saving all new appendants for
the next sweep. For any r older records the test has two outcomes.

| Word at phase 4 | After one sweep | Subsequent outcome |
| --- | --- | --- |
| Yʳ Y P | Yʳ⁺¹ Z | Yʳ⁺² X, then Yʳ⁺² P |
| Yʳ K P | Yʳ⁺¹ 0 Z | Empty after 31r + 54 commands from the test |

[The controlled bit](../../../Rule30/BobbinLoopStart.lean) reaches
the head at phase 3. At that moment P is waiting ahead of the
r + 1 previously written Y records. A high appends a singleton zero.
It precedes the Z that P will write. With n = r + 1 the rest of the
[drain](../../../Rule30/BobbinLoopDrain.lean) runs through
Yⁿ X 0, Xⁿ Y, Xⁿ 0, Xⁿ, n zeros and the empty word. The ordinary
K input first empties after 58 commands including the initial zeros.
The [live input](../../../Rule30/BobbinLoopLive.lean) returns to the
test with one more Y each time.

## A physical contact with two checks

The [encoder](../../../Rule30/BobbinLoopFixed.lean) uses shared
periodic exteriors. It copies source bit 8 to site 2563, counting
bits from zero. One unassisted Rule 30 update produces the two
possible markers in sites 2558 through 2562. At the same tick
sites 2557, 2569, 2568, 2573 and 2566 spell P.

The input bit changes **three** nearby sites. To tell which one
controls the outcome, change only the last marker bit at 2562 on
a separate copy. Leave its two changed neighbors alone.

| Input bit | Intervention after one tick | Sites 2562–2564 | First alarm from the input |
| --- | --- | --- | --- |
| 0 | None | 001 | Never |
| 1 | None | 110 | 6,489 |
| 0 | Set 2562 high | 101 | 6,489 |
| 1 | Set 2562 low | 010 | Never |

[All four resets](../../../Rule30/BobbinLoopRestore.lean) follow the
last marker bit. The [same detector](../../../Rule30/BobbinLoopVerdict.lean)
looks for a fixed word at sites −18,929 through −483. Once it fires,
it repeats every 69,537 ticks. Lean checks every tick including the
period before the reset. The two ordinary trajectories use no edits.

## The live loop

Let T = 69,537. Sites 2558 through 2563 repeat these readings from
every time 3kT on the live input.

| Offset | Six adjacent cells | Reading |
| --- | --- | --- |
| 0 | 110000 | The eastern five spell P |
| 1 | 001000 | The western five spell Y |
| T | 001101 | The western five spell Z |
| 2T | 001000 | Western Y and eastern X share the high at 2560 |
| 3T | 110000 | P returns |
| 3T + 1 | 001000 | The next Y test |

The [causal checks](../../../Rule30/BobbinLoopCause.lean) also work
on separate copies. Muting the high at 2560 in the Z row prevents
the next Y. Muting it in the overlapping Y/X row prevents the next P.
In each case the next six-site reading is `001101`. Raising the
last X bit at 2563 instead makes `01001` and gives the first alarm
76,026 ticks later. Raising the last Y bit at any P test gives
the first alarm 6,488 ticks later. The central-high vetoes probe
physical dependence. They are outside the two ordinary source inputs.

## What the reader and controller can use

At tick 1 + kT the [reader](../../../Rule30/BobbinLoopRead.lean) uses
one row. Its easternmost high at 133560 + kT locates the slots.
A finite triangular map on the current suffix beginning at
2426 + (k−i)T − 303 recovers the five sites emitted at 304 + iT,
for each i less than k. Keep every Y, then append the local Y and
the active five bits. The local Y is contiguous at P tests. On X
and Z turns its five sites are 2554, 2558, 2560, 2555 and 2562.
This yields the complete live queue at every sweep boundary,
with length 5(⌊(k + 1)/3⌋ + 2). No prior samples are inputs.
The same reader gives Yʳ K P at a diagnostic stop on turn 3r.

The controller only needs a bounded local register. Replacing
**every** site east of 5533 at a test preserves all later six-site
returns and all alarm times, by [isolation](../../../Rule30/BobbinLoopLimit.lean).
Older records remain independently readable on the live orbit.
They do not steer the controller. The live local pattern repeats,
and no data-dependent later stop occurs on that ordinary run.
The result gives a restricted source family and a sweep reader.
An arbitrary program compiler, intervening command traces and a
full reader for the drain remain open.

## Reproduce from the repository root

```sh
lake build Rule30.BobbinLoopResult
make orbit_fast preload_fast
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_loop.py' -v
python3 -m research.bobbin.loop.bobbin_loop
python3 -m research.bobbin.loop.bobbin_loop --bit 1
python3 -m research.bobbin.loop.bobbin_loop --bit 1 --flip 1 2562
python3 -m research.bobbin.loop.bobbin_loop --flip 208612 2562
```

The [replay](bobbin_loop.py) prepares an exact finite cone of the
fixed background before inserting the input bit. The default live
run reads Y Y P at turn 3. The last command changes only the returned
contact, reads Y K P and sees its first report at tick 215,100.
Python samples the scheduled detector windows. The all-tick claims
are proved in Lean.
