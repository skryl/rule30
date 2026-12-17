# A generated FIFO decision rewrites the next command

The two independently written digits in [KillPin](../kill_pin/README.md)
can control a new physical command after crossing an arbitrary older
word. The high bit of a 19-cell command is written by a collision.
It launches one of two packets, which select between restarting the
cyclic tag round and leaving the queue empty. The return goes to the
original station at **−2**. This can happen repeatedly on one orbit.

Only the decision bit at **−303** and a high guard at **−302** need to
survive on the east side of the cut. Replacing every cell east of the
guard still gives the same command, next station state and unread
program. Replacing the bit as well selects the opposite command.
No such replacement occurs in the ordinary run.

## The physical connection

At tick 659 of a ten-turn table that outputs label 0 or 2, the nine
cells from −312 through −304 are the low-first word 74. The raw bit
b at −303 is high for label 2, and −302 is always high. Three more
western cells extend the nine to the low-first word 598.

The operation with 12 control cells, 8 ticks and cut 7 transfers b
to −307 with a high guard. Its entire western continuation is free
to program. To connect this eight-tick operation to the earlier
table, advance its compiled lower row by four ticks and take the
part below −308 as the table's continuation. The known nine cells
and left permutivity uniquely recover the intended lower row at
the contact. The same construction works for every output of
every ten-turn table restricted here to labels 0 and 2.

Two copies using 8 cells, 6 ticks, word 55 and cut 5 bring the bit
to −311. The western tape now presents a digit d and a blank gap.
For arbitrary nonnegative gap parameter k the two inputs start at
−313 − 2k and −311, then travel toward one another for k ticks.
One tick later, at −312 − k, their XOR becomes the high bit of
command 123171 or 385315. The [rewrite receiver](../../double_tape_pent/rewrite/README.md)
reads that command. Its output can be sent to either of two
arbitrarily chosen five-state labels, returning to −2 after
7708 + 11k ticks from the beginning of the table.

## Matching the stationary clock

For k = 9 the new return takes exactly **7807 ticks**. It matches
an ordinary table extended by seventeen turns preserving its result.
Both reach the same eight-cell packet at −410 and the same Flash
detector. Here are the exact readings within the rewriting pass.

| Tick | Site or interval | Meaning |
|---:|---|---|
| 659 | −303, −302 | b and its guard |
| 667 | −307, −306 | b and guard after the first transfer |
| 679 | −331 through −310 | d, nineteen zeros, b, guard |
| 688 | −322 through −319 | d, zero, b, guard |
| 689 | −339 through −321 | Command with high bit d XOR b |
| 754 | −350 through −343 | Packet 2 or 3 of the receiving device |
| 884 | −410 through −403 | Output packet shared with ordinary jobs |
| 1339 | Starting at −5006 | Flash word for the output label |
| 7807 | Station at −2 | Next state and fresh program |

A mixed program can specify any stream of direct tables and these
rewrites. Each of the five stationary detector words is exact on
every tick. The label-zero word is 4450 cells long. Its occurrence
requires no knowledge of the pass number, input length or time.

## Recurrent cyclic tag interpretation

Start with a, its complement, b, its complement, an older word D and
a final one. The first four source rules write two independent
singleton digits behind D1. Returning digits and their payloads have
the FIFO order proved in [KillPin](../kill_pin/README.md). For
any truth function h and pending digit d the route here restarts
with 01 and a regenerated older word M when d XOR h(a,b) is high.
Otherwise it empties. D and M have the same arbitrary length r.
After exhaustion the preloaded program keeps the label zero.

Put P = 4r + 16. Pass zero initializes the station. Pass P, and
every following positive multiple of P, uses a live rewrite. All
other passes are ordinary. The two raw writes on −301 occur at
ticks 16277 and 39698 of the first round. The same readings recur
every 7807P ticks while the queue is live. Three fixed sites of
the common packet, −408, −407 and −403, give every source head
including empty. Individual head reads use pass timing. The empty
detector applies continuously.

For D = 1, M = 0, d = 0 and NAND, both writes high give an empty
queue. Each row below is a separate trial on the same initial row.
Either earlier edit preserves every older read.

| Single edit starting from 11 | Decision at 156799 | Command at 156829 | First empty reports |
|---|---:|---:|---|
| None | 0 | 123171 | 157479, 165286 |
| −301 at 16277 | 1 | 385315 | None ever |
| −301 at 39698 | 1 | 385315 | None ever |
| −303 at 156799 | 1 | 385315 | None ever |
| −321 at 156829 | 0 | 385315 | None ever |

On 01 the same two late edits can stop any later round. The
detector law for an intervention covers every tick, including
those between the edit and the first possible report.

## Scope

The route, pending digit and older words are fixed before launch.
The live pair alone chooses the rewritten command. All four pairs
share the same exterior and differ only within −2 through 31.
With T = 7807(1 + 2P) the patch length plus western period is at
most 46 + T + 2^(2T). The physical command sites are reused, with
a new preloaded pending digit each round. This implements a
bounded live register. Returning an unbounded collection of
independently generated digits remains open.

## Proofs and replay

Import `Rule30.DoubleRelayKillPinRingNand`. The names below are
relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin`.

* `Spur.tableReady`, `Spur.Ready.send` and `Spur.Ready.align` prove the transfers.
* `Meet.converge`, `Meet.receive`, `Meet.sent` and `Meet.changed` cover any gap.
* `Job.Path.detect` and `Job.Join.all` prove recognition on mixed programs.
* `Ring.encoded`, `Ring.bound`, `Ring.faithful` and `Ring.halts` connect the source.
* `Ring.generated`, `Ring.crossed`, `Ring.reused` and `Ring.computed` trace the digits into the new word.
* `Ring.isolated`, `Ring.discarded`, `Ring.sameAlarm`, `Ring.interrupted`, `Ring.restored`, `Ring.nandChange` and `Ring.suppress` prove the interventions.

The replay prepares a finite prefix for the requested horizon.
It reads actual packets, commands, full detector words and station
states. Add `--every-tick` to compare all five detector words at
every tick as a separate check.

```sh
lake build Rule30.DoubleRelayKillPinRingNand
python3 -m research double_relay_kill_pin_ring 1 --later 0 --pair 11 --flip A
python3 -m research double_relay_kill_pin_ring 1 --later 0 --pair 01 --flip command --every-tick
python3 -m unittest discover -s tests -p test_double_relay_kill_pin_ring.py -v
```
