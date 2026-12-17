# Slant, a two-rule comparison with an alarm on generated data

[Slant.exact](../../../Rule30/PentaSlantSignal.lean) gives a fixed Rule 30
alarm for a nonregular family of cyclic tag inputs. Both binary fields
are arbitrary. The row has one independently replaceable region per
input bit. The installer uses the field lengths, constant padding and
the individual bits. No counts or answers enter the installation.

**Watch sites −12 through 0 for `0010101101010` at every tick.**
A hit occurs exactly when the tag execution empties. One physical pulse
traverses the first generation of records. At each record the first
departure from a 17-tick moving clock gives a read time. That time
depends on the preceding records. The stationary alarm itself needs
no clock, addresses or externally supplied controls.

On an unbounded family of ties, erasing **one generated high at its
read** launches a new pulse. This reverses the stationary verdict.
[Slant.causal](../../../Rule30/PentaSlantFaultSignal.lean) also proves the
corresponding cyclic tag edit, at that exact command with the rest
of the tape unchanged, causes the looping computation to halt.

**Scope.** A first-generation symbol and its input share one initial
packet. The periodic phases already encode the possible observations.
Rule 30 propagates a physical comparison of the two fields. The proof
reduces later halving sweeps to this comparison. It does not show a
physical FIFO repeatedly writing every later generation, or a general
halt detector. Rule 30 universality remains open.

## The tag source

Only a high appends. At even commands it writes `10`, and at odd
commands it writes `0`. Given arbitrary binary words u and v, append
|u|+1 ones to each, obtaining l and r. Make the initial tape from l,
then r, with one four-bit frame per letter.

| Field | Letter 0 | Letter 1 | Appended on 1 |
| --- | --- | --- | --- |
| l | 0000 | 1100 | 100 |
| r | 0000 | 0110 | 010 |

Let a and b count the ones in l and r. The
[first sweep](../../../Rule30/PentaSlantSource.lean) produces
`(100)^a (010)^b`. For **all** l,r, even without padding, the
source reaches an even-phase `1010` cycle exactly for
**b ≤ a < 2b** and empties in all other cases. Padding ensures a < 2b,
so emptiness is equivalent to fewer ones in u than in v.

For a proof, record the phases of just the highs in the pending tape.
Let q be the phase at the current write pointer. One
[complete sweep](../../../Rule30/PentaSlantSweep.lean) acts on this list
in order. A zero adds q to the new list. A one toggles q. The two
original alternating runs of lengths 2a and 2b each
[shrink to a rounded half](../../../Rule30/PentaSlantFold.lean) on each
sweep. Their boundary stays at a repeated digit. If the first run
starts low, the interval condition on the two current run lengths
A and B is B ≤ A < 2B. If it starts high, use B < A ≤ 2B.
[Both conditions](../../../Rule30/PentaSlantBand.lean) are invariant under
the transition with its appropriate rounding. The small cases give
exhaustion or the recurring pair.

* [Depth](../../../Rule30/PentaSlantDepth.lean) shows there are at least two
  high commands in the tape after j full sweeps whenever
  2^j ≤ 2(|u|+1). Both outcomes admit arbitrarily many productive
  generations.
* [Memory](../../../Rule30/PentaSlantMemory.lean) proves that for fields of
  length n, every one-pass summary of the first field that can
  decide the result after the second needs at least n+1 states.
  This lower bound allows the algorithm to know n. The original
  tag halting language is nonregular.
* [Slant.full](../../../Rule30/PentaSlantAlarm.lean) also handles both
  inequalities without padding. It uses a different fixed 171-site
  [Siren](../../hidden_tile/siren/README.md) detector, with two prepared jobs.
  They test l followed by the complement of r against |r|, and
  two copies of r followed by the complement of l against |l|+1.

## Physical routing and observations

The padded version uses [Balance](../../hidden_tile/balance/README.md). Put
N = |l|+|r|, g = ⌈N/200⌉ and k = |r|. The physical payload is g zeros,
then l, then the complement of r. Its length is M = g+N. The fixed
periods outside the patch are 2 and 26. One 8280-site block per bit
sets the [period-17 clock](../../../Rule30/PentaSlantSlot.lean). The initial
timing stripe uses M and k. If h is the total number of high blocks,
a hit occurs iff h < k. On a hit the first tick is
1224 + 7140M + 1326h. With h ≥ k the western region through −7
becomes stationary and the marker is excluded forever.

For frame i starting at zero, put q = i+g and
J = 90 + 1140M − 8280(q+1). All offsets below denote physical
site J + tick + offset, in increasing order. Write H for the
number of high blocks strictly before this frame.

| Observation | l | r |
| --- | --- | --- |
| Input tick | 34i+13 | 34i+5 |
| Four input offsets | 197,198,199,203 | 245,249,250,253 |
| Write tick | 34i+26 | 34i+9 |
| Three payload offsets | 197,198,199 | 249,250,251 |
| Validity offset | 204 | 253 |
| High-issuing offset | 197 | 250 |

All input and write times precede every generated read. At offset
8280 the [first clock mismatch](../../../Rule30/PentaSlantClock.lean)
occurs at tick T = 77 + 7140q + 170H. At T the contiguous packet
is again `100` or `010` with a true validity bit on an active
frame. An inactive frame gives `000` with false validity.
[Contact.actual](../../../Rule30/PentaSlantRecord.lean) identifies the
displayed data with the actual source appends and their later FIFO
positions. At command 4i the write address is 4i plus the current
tape length. Each active frame adds three to this pointer and
changes the pulse duration by 170 ticks, positively in l and
negatively in r. [The timing equations](../../../Rule30/PentaSlantDelay.lean)
recover this pointer at every frame boundary.

## Three diagnostic experiments

1. Change just the high-issuing cell at the input visit. Its digit
   at the write and at the return changes. Changing that digit only
   at the write also changes its later read. These tests leave the
   later validity bit unchanged.
2. At a slot's first clock mismatch, replace its western 8226 cells
   by the other bit's plate at the same phase. The other positions
   are unchanged. [The full future](../../../Rule30/PentaSlantVisits.lean)
   is exactly the one from the altered input. Including the entire
   pre-edit history, the physical verdict now agrees with the
   altered source. The 54 remaining cells carry the common pulse.
3. Suppose u and v have the same count, at least two, and
   |u|+|v| ≥ 41. Select the second high in u. Its generated `100`
   begins at command 4N+3. At the moving read T flip only the high
   at J+T+197. The result is `000` with validity still high.
   [A new pulse](../../../Rule30/PentaSlantFault.lean) reaches the western
   edge of that slot 161 ticks later. It traverses every remaining
   block. [The fixed detector](../../../Rule30/PentaSlantFaultPulse.lean)
   fires at tick 1224 + 7140M + 1326(k−42). This is a guaranteed
   hit. The original orbit stays silent forever. In the tag system
   [changing that same head](../../../Rule30/PentaSlantFaultTape.lean) makes
   the subsequent [generated sweeps](../../../Rule30/PentaSlantFaultSweep.lean)
   shrink to empty.

The third test proves one-cell sensitivity of the verdict. The extra
physical pulse advances by the time of 42 high-block increments.
There is no claim that the edited physical trajectory displays all
subsequent symbols of the edited tag system. None of these edits
occurs in the normal orbit.

## Independent checks

```sh
lake build Rule30.PentaSlantFaultSignal
make hidden_tile_pin orbit_fast
python -m research penta_slant 0 1 --all-seams
python -m research penta_slant --cut 10000000000000000001 110000000000000000000
python -m unittest discover -s tests -p test_penta_slant.py -v
```

For u = 0 and v = 1 the tag tape first empties at command 48 and
the fixed detector fires at tick 53856. For the longer tie in the
second command the unedited source reaches its cycle at command
608. Its edited continuation empties at 617. The generated command
335 was observed at tick 143047, site 65214. Direct cone replay
found the first edited alarm at tick 600984 and no unedited hit
through the deadline. Infinite silence is a theorem.
