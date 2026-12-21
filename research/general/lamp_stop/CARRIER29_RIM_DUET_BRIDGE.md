# A zero decision starts the next count

A [Duet](CARRIER29_RIM_DUET.md) register takes 464 ticks per round.
A 199-ray receiver reads its high bit at age eight, while any remaining
rounds still run. The bit selects one of two words. Rule 30 counts the
ones in the selected word and presents the result in the same register
format. The initial row contains both words. The transition takes place on
one unmodified orbit.

There are three distinct uses of this construction.

| Use | What repeats | Observation |
| --- | --- | --- |
| Finite sequence of different banks | A new bank at each step | Fixed 193-site detector on zero at the end |
| One bank forever | Fresh copies of that bank, on a common eventually periodic supply | Moving decisions, indefinitely |
| Revisit the first bank | The same physical rays at successive clock periods while an old countdown runs | A new tally at each visit, with a stationary detector available at a scheduled visit |

The second use has finite control. Its initial count can be arbitrarily
large, but the later counts can only be the two installed tallies. The
third use preserves information about that larger count for much longer.
It still needs an appointment to attach the stationary detector. These
results leave unbounded conditional execution with an intrinsic halting
event open.

## Contact at age eight

Measure ray `i` from a register cut `n` by reading site `t − n − i`
at tick `t`, before a common spatial translation. An initial count
`r` is encoded by `16r` at phase one. Later counts use `16r+1` at
phase zero. Both give exactly `r` arithmetic rounds and marker C.
Initialize the pair and flag to `(1,1)`.

| Age | Physical effect |
| ---: | --- |
| 1 | Rays 10 through 0 spell `10010111001` on zero and `10010111000` on positive counts. |
| 8 | Ray 10 is one exactly on positive counts. The preceding western trace is `12201212` in both cases. |
| 8 to 155 | The 199 rays send 148 common clock trits, starting at phase 26. |
| 156 | The outgoing flag begins. It selects a fresh pair of words. |

The receiver proof checks four finite
[certificates](../../../Rule30/LampStopCarrier29RimQuarterDuetBridge.lean).
The [physical transfer](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeGate.lean)
recovers the entire following tape. It works with either natural high
value and also with a diagnostic inversion of ray 10 alone at age eight.
That inversion exchanges the two choices on the original prepared input.

The [bank](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeBank.lean)
uses eight copies of each command. A tally `p` becomes the next code
`16p+1`. For a bank of length `m` the cut advances by
`10841+31344m` rays. From one machine start to the next, phase one
costs `7710+22712m` ticks and phase zero costs `7768+22712m` ticks.
These costs are independent of the incoming count. A long countdown
overlaps many later tests.

## Different banks or an infinite supply

A [program](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeProgram.lean)
is a list of banks. The initial word enters sixteen times. On each
prefix, the next high indicates whether the current count is positive.
The [stationary detector](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeDock.lean)
starting at site −194 fires exactly once if the final tally is zero and
is silent forever otherwise. A [single high inversion](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeTest.lean)
at any stage evaluates the remaining program from the opposite branch.

With one repeated bank, the installation adds a positive number of rays
in front of its continuation. The nearest `j` blocks therefore stabilize
after `j` installations. This gives a unique
[infinite tape](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeStock.lean).
A [return](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeLoop.lean)
to the same tape and the spatial periodicity bound give an eventually
periodic western exterior. The [physical launch](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeWall.lean)
holds its phase fixed across all initial counts. Adding 203 neutral slots
changes the number of periods by 3,416 and preserves the eastern phase.
The period bound is large. A replay asks for the needed finite prefix of
this one infinite supply.

## The earlier count still matters

For a literal input word `w` take 128 copies and pad with passive slots
to length `406(8 floor(|w|/7)+2)`. The initial register executes
`8i+6` rounds with `i = 427 floor(|w|/7)+106+weight(w)`. The
[first moving hit](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeWitness.lean)
on the old eleven rays occurs at

```
403185 + 1585024 floor(|w|/7) + 3712 weight(w).
```

No earlier tick, even during launch, has that word there. At every
candidate `8j+6` up to the hit, two pairs of cells originally inside
the receiver [perform arithmetic](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeWake.lean).
The operands are zero and either zero or two. A pending countdown
selects complement modulo four, and exhaustion selects increment.
[Planting or erasing](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeChoice.lean)
the distinguishing bit at age one reverses both results while preserving
both operands.

For example, use the alternating bank with words `0,1`. Start from a
single bit `b` followed by `7n` zeros. All the forward highs
[agree forever](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeOverlap.lean)
for `b=0` and `b=1`. Already `14+52n` of those decisions precede
the first old hit for `b=0`. For `n=0` the fourteenth high arrives at
403,176. Nine ticks later the old marker appears only for zero. The two
arithmetic results differ at 403,193 and 403,194. Editing that marker
[leaves all future forward highs unchanged](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeProtected.lean).
The later arithmetic uses the old count on a different part of the same orbit.

## Return and a scheduled stationary signal

Every two pending rounds the eleven working rays return. Extending
through an arbitrary extra ray at worst doubles this time. A finite
[aperture argument](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeReissue.lean)
therefore returns an entire bank and any fixed finite sequence of
additional banks. A fresh assignment is [physically present](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeEpoch.lean)
at each such epoch, including the zero epoch.

A sharper [stride argument](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeStride.lean)
splits the period 928 into 29 sequences of period 32. Applying binary
time differences to each residue permits two further rays per doubling.
For `2k` extra rays take any `h` with `31+k < 2^(5+h)`. The
[return bound](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeMixed.lean)
is then `2^(h+k+1)` rounds. For the 32,457 rays of a one-command
[bank](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeMixedBank.lean)
we may take `k=16229` and `h=9`. This reduces the sufficient spacing
from `2^32458` to `2^16239` rounds. It is an upper bound, still
exponential in the aperture.

To [schedule a release](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRelease.lean)
use 32 copies of the input padded to `4060M` slots. The initial
countdown is `4270M+2 weight(w)`. At tick `6936+1981280M` the
remaining count is exactly twice the weight. A one-command bank with
words `1,0` transfers its positivity to another Duet. The
[fixed detector](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeStation.lean)
fires exactly on zero, at a date determined by `M`. Its western and
eastern backgrounds have periods two and 35 with fixed phases across
all inputs and delays. Inverting just the high of the old register at
that tick reverses the all-time alarm decision.

## Replays

Build `orbit_fast` and `preload_fast` for accelerated replays.
The optional detector also uses `hidden_tile_pin`.

```sh
python -m research.general.lamp_stop.carrier29_rim_duet_bridge 101 010,111 1,0
python -m research.general.lamp_stop.carrier29_rim_duet_bridge 0 1,0 --alarm
python -m research.general.lamp_stop.carrier29_rim_duet_loop 427 0,1 --steps 7
python -m research.general.lamp_stop.carrier29_rim_duet_watch 0 --steps 14
python -m research.general.lamp_stop.carrier29_rim_duet_watch 1 --steps 14 --toggle 0
python -m research.general.lamp_stop.carrier29_rim_duet_release 1
```

The last replay stops at the second register. The Lean theorem also
covers the entire stationary alarm suffix. The detector replay of a
single immediate bank samples the appointed reporting tick and its two
neighbors. The proof covers every tick. The edit and toggle options
are causal diagnostics in separate runs.

## A gate without an appointment

A separate [repeating Q construction](CARRIER29_RIM_DUET_FAN.md) lets
the unknown expiry reach one fixed two-word receiver. A table indexed by
the input weight controls the first answer and a fresh physical charge.
It uses linear explicit space and has no preloaded test date.

An [earlier two-input gate](CARRIER29_RIM_DUET_ROUTE.md) now chooses
between two independent commands at that address. The selected
command supplies a new marker and a subsequent physical gate.
