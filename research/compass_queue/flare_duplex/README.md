# Duplex · two generated returns at a stationary port

One Rule 30 installation distinguishes two dates of exhaustion and
a productive orbit. The fixed receiver reads **site 2 on every tick**.
The first `00` ends at the first empty command, or never appears.
The inspector can check every head on two other fixed columns and
read the complete queue whenever a live eight-command round begins.

The cyclic tag program is `(10, ε, 0, 1, 1, 10, 0, 111)`. Start in
phase zero with `a1b1`. Here are all four unedited runs.

| Input | Live queues at successive returns | First empty command | First site-2 double zero ends |
|---|---|---:|---:|
| 0101 | 0101 → 0 | 9 | 50 |
| 0111 | 0111 → 0 | 9 | 50 |
| 1101 | 1101 → 0111 → 0 | 17 | 94 |
| 1111 | 1111 → 1111 → … | never | never |

Every return after the first consists entirely of symbols written
during evolution. On the longer branch the eight first commands
generate the same queue as another admitted input. Its head 0 is
read on the next round. A second scan then produces and reads the
last singleton. There is no trial timeout or externally armed clock.

## Seed and raw contacts

Start from `x(j) = Flare.bit(38+j)` on the entire line. This period-143
row returns after eleven ticks. Replace site 20 with 1−a and site 48
with 1−b. All four inputs use the same two tails and 29-cell patch
extent. Only these two independent input cells can change.

At ticks 44r+5, while the queue remains live, read site 41.

* If it is low, the queue is the one-symbol word at site 25.
* If it is high, the four symbols are site 25, site 41, the complement
  of site 47 and site 26, in that order.

For the 1101 input the three reads occur at ticks 5, 49 and 93.
The final 0 is deleted at tick 94. For the 1111 input the same
four sites give 1111 every round forever.

The following additional audit reads one raw head per command.
For step 8r+i add 44r to the tick in the table. At a given step
the head is inspected only when the source is nonempty.

| Phase i | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Tick | 5 | 6 | 16 | 19 | 28 | 34 | 37 | 39 |
| Site | 25 | 25 | 41 | 25 | 41 | 25 | 41 | 25 |

The alarm needs none of these sample times or panel cells. Until
the first empty command its column follows `01111011111` repeatedly.
A first missing high ends the first double zero. Lean identifies
whether the queue has halted by **each** command using this detector.

## Swapping the first evolved head

At tick 5, flip just site 25 on a comparison copy. The **entire row**
now equals the row from the opposite first input with b unchanged.
Every subsequent row agrees, including the stored queue and its later
contacts. In particular the 0101 case now reaches the later alarm at
94. Changing 0111 the same way prevents any alarm.

On the productive 1111 orbit perform the same flip at tick 44r+5
for any r. The unedited queue has already been fully regenerated
when r is positive. The panel changes from 1111 to 0111 and every
later head agrees with the changed source. The first double zero
ends at 44r+50. For r = 39 these times are 1721 and 1766.
The original orbit and geometry are independent of r.

The fixed program has a bounded family of reachable queues. The
phase-indexed head observations certify this family. They give no
rule for writing or storing an arbitrary larger queue. Late changes
are causal experiments on separate copies.

## Checks

```sh
lake build Rule30.CompassQueueFlareDuplexEdit
python -m unittest discover -s tests -p test_compass_queue_flare_duplex.py
python -m research compass_queue_flare_duplex 1101
python -m research compass_queue_flare_duplex 1111 --rounds 43 --edit-round 39
```

The Lean namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex`.
The source proofs include `generated`, `turn`, `rotated`, `returned`
and `exhausted`. The board and reads are checked in `encoded`,
`literal`, `exchanged`, `heads`, `queue`, `fresh` and `twice`.
The alarm and intervention results include `alarm`, `byStep`,
`correct`, `both`, `continuation`, `exchangedPanel`, `causal`
and `afterChange`. Finite checks use kernel reduction. The direct
Python replay compares finite light cones and all inspected source
states. The infinite productive case and unbounded delay use Lean.
