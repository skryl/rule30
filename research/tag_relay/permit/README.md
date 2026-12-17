# One physical permit for a whole cyclic-tag appendant

On every turn, the head at a stationary Rule 30 register becomes a
bit at site **3379**. A one appends this turn's complete word behind
the waiting digits. A zero leaves just the waiting digits. The same
gate handles words of lengths zero through three. Both older digits
remain readable beside the permit.

The [main theorem](../../../Rule30/TagRelayPermitExperiment.lean) covers every
cyclic tag program on trajectories satisfying Holly's
[three-slot condition](../../../Rule30/HiddenTileHollyQueue.lean). A represented
queue is empty or has at most three digits and ends in one. Every
queue on the trajectory must be representable. This includes programs
with long or noncanonical words if the computation never issues them.
The encoder depends on the rules alone. For a fixed program all inputs
share periodic backgrounds, and only sites 0 through 10 can vary.

## An append governs the next use of the same rule

Start with queue 1 and cycle through **11, 01, ε, 01, 1, 111, ε, ε**.
The first column repeats modulo eight. Each new turn takes 69,537
ordinary Rule 30 ticks.

| Turn | Queue | Rule | Permit | Issued | Returned queue |
| ---: | --- | --- | ---: | --- | --- |
| 0 | 1 | 11 | 1 | 11 | 11 |
| 1 | 11 | 01 | 1 | 01 | 101 |
| 2 | 101 | ε | 1 | ε | 01 |
| 3 | 01 | 01 | 0 | ε | 1 |
| 4 | 1 | 1 | 1 | 1 | 1 |
| 5 | 1 | 111 | 1 | 111 | 111 |
| 6 | 111 | ε | 1 | ε | 11 |
| 7 | 11 | ε | 1 | ε | 1 |

On turn 1 the new 01 goes behind a one from the earlier 11. The
older digit is consumed first. On turn 3 that new zero becomes the
permit for another 01. The register still has a one waiting. The
[feedback proof](../../../Rule30/TagRelayPermitEcho.lean) follows this
dependency on arbitrarily late repetitions. The sensor column at
−850 repeats from tick zero with period 556,296.

The diagnostic copies change **one cell** only, then let Rule 30
run. Write n for the cycle number, starting with zero.

| Edited permit | Effect | First empty turn | First spatial and vertical starts | First missing high |
| --- | --- | ---: | ---: | ---: |
| Turn 8n + 1 | Suppress 01 | 8n + 3 | 556296n + 209576 | 556296n + 209902 |
| Turn 8n + 3 | Force 01 | 8n + 8 | 556296n + 557261 | 556296n + 557587 |

The clock agrees with the unedited one at every other tick. Each
missing high and each detector start recur every 69,537 ticks.
For n = 0 the changes occur on ticks 131,768 and 270,842. They are
separate experiments using the very same initial data and commands.

## Physical interface

All offsets below are relative to tick 69,537 k. Packed words use
the western site as the low bit. The last two queue digits occupy
the waiting slots, with zeros for unused positions.

| Tick offset | Sites | Contents |
| ---: | --- | --- |
| 0 | 4, 6, 7 | Complemented head, second, third |
| 59,241 | 4752 onward | Arrival from the Holly flight |
| 62,101 | 3432 onward | One of eight common routing phases |
| 62,231 | 3353 through 3371 | Receiver command, 388820 for rule 1 and 29403 otherwise |
| 62,231 | 3379 | Permit equal to the original head |
| 62,231 | 3380, 3377, 3373 | Second digit = ¬x3380 ∨ (x3377 ∧ ¬x3373) |
| 62,231 | 3377 | Third digit |
| 69,537 | 4, 6, 7 | Returned register, in the same convention |

The 220-command lead, nine spins and opcode 231851 are common to
all appendants. The permit and both waiting digits are available
before the first command that depends on the appendant. The
receiver takes ten commands, including nine spins. A final block
of 552 commands selected by the appendant restores the register.
At the intervention site one can set either value. The result is
the old tail followed by the chosen word if permitted, subject to
capacity. If the append would overflow, the physical device leaves
just the tail. A noncanonical rule is encoded as empty. The source
theorem uses neither fallback on an actual issued word.

The [path certificates](../../../Rule30/TagRelayPermitPath.lean) cover both
permit values for all four pending pairs with unrestricted eastern
material. The [receiver](../../../Rule30/TagRelayPermitTurn.lean) recovers
the same entire unused western program after either choice. The
[command tables](../../../Rule30/TagRelayPermitKeys.lean) are checked in Lean.

## Detection and scope

The [column and spatial proofs](../../../Rule30/TagRelayPermitAlarm.lean)
use the existing Holly detectors without a phase input. The
18,447-cell word beginning at −18929 occurs at exactly the same
start times as the 18,080 consecutive sensor samples. These are
69,537 k + 965 for precisely the empty turns k. The missing high
is at 69,537 k + 1291. The [edit proof](../../../Rule30/TagRelayPermitEdit.lean)
includes windows that straddle an intervention, and the
[tag adapter](../../../Rule30/TagRelayPermitTag.lean) identifies the new
queue immediately and on all subsequent fitting turns.

This extends the kinds of appends controlled by a live bit. The
register still holds three digits. The turn duration is fixed even
though the number of digits written varies. The
[periodic west](../../../Rule30/TagRelayPermitPeriod.lean) can depend on the
program. No unbounded queue or universality follows.

## Replay

```sh
make preload_fast orbit_fast
lake build Rule30.TagRelayPermitEcho
python3 -m research tag_relay_permit
python3 -m unittest discover -s tests -p test_tag_relay_permit.py -v
```

The [replay](tag_relay_permit.py) builds the required finite cone
from the cyclic table before choosing the seed or the diagnostic.
It samples the entire sensor column and compares every complete
vertical window. The [tests](../../../tests/python/tag_relay/test_tag_relay_permit.py) also
run all 128 combinations of input, represented appendant and
permit through the 10,296-tick return from site 4752.
