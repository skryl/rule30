# Dock · reading a whole cyclic tag queue from the current row

For the program **(ε, 01)**, take any positive number m of copies of
`01`, with or without one trailing zero. Every input now has a distinct
Rule 30 trajectory. From the current row and the position of a moving
read port, one can recover the **entire tape and control state** on
every command, including the first empty tape. The decoder takes no
input length, absolute date, phase or earlier tape.

The **halt detector** only observes site 2 on every ordinary tick.
It needs neither the port nor the tape decoder. A four-site alternative
recognizes the spatial word `0011` at −2 through 1.

| Initial queue | Behavior of the read port | First empty command | First site-2 `00` ends |
| --- | --- | --- | --- |
| (01)ᵐ | Moves east, then oscillates between two sites | Never | Never |
| (01)ᵐ0 | Turns at command 2m+1 and follows the generated heads west | 4m+1 | 572(4m+1)+39 |

The first spatial report is one tick after the first vertical report.
Both detectors stay silent forever on every productive input.

## Two local measurements per move

Start at −265. Every 572 ticks read b at the port and read h at offset
+107 one tick later. Equivalently compute h by applying Rule 30 once to
the current row at offsets 106 through 108. These are read-only probes.

* Read the head as b XOR the test that the current position is 21
  modulo 572.
* Move 286 sites west if b is high or h is low. Otherwise go 286 sites
  east.

The same rule applies forever. Every move toggles the position's residue
between 21 and 307, so no separate control bit is needed. On command
rows, the cell at 21 itself is high exactly at exhaustion. The two
always-on detectors above avoid any need for command synchronization.

## Where the queue information lives

Write P(k) = 21 + 286k. The [encoder](../../../Rule30/FlareDockCode.lean)
puts a 110-cell patch at P(4m+1), between a fixed period-143 left
background and an all-zero right background. Only its first bit differs
between the two inputs of the same m. It is the complement of the last
letter. Cells 102 through 109 of the patch are `00001101` in increasing
site order.

This adds a [protected boundary](../../../Rule30/FlareDockWall.lean) to
[Intercept](../intercept/README.md). At every command the two measurements
at P(k) are (0,1) until the **first mark**. For a productive input this
mark is always (0,0) at k=4m+1. For the terminating input it is (1,h)
at k=4m+1−j on command j. The proof checks all possible nine-bit
boundary words at the relevant phase. The region beyond those words
can keep changing.

To recover the whole tape, scan P(0), P(1), … for this first mark.
This is an optional spatial scan of unbounded length. The port does
not perform it to move, and it has no role in the alarm.

* A boundary mark gives m by integer division of k by four. The
  alternating tape is at its even phase or missing its leading zero.
* Before meeting an incoming mark, the port's distance from −265
  counts the consumed letters in units of 286. Together with k this
  determines how many initial pairs remain and how many fresh pairs
  have been appended.
* From contact onward k is the exact remaining queue length. The
  queue is a suffix of the generated alternating tape.

For example, on `0101010` the first full replacement of the tape
occurs at tick 4,004. The port meets the mark at 1,737, k=6, and
reads `010101`. At tick 7,436 the mark reaches 21 and the tape is
empty. Site 2 first reports at 7,475. On `010101` the port eventually
alternates between 3,453 and 3,739.

## Verification and limits

* [Bank](../../../Rule30/FlareDockBank.lean) and [Port](../../../Rule30/FlareDockPort.lean)
  prove the first mark, the entire path and every live head.
  [Read](../../../Rule30/FlareDockRead.lean) gives the direct tape formulas.
* [Alarm](../../../Rule30/FlareDockAlarm.lean) and
  [Simulation](../../../Rule30/FlareDockSimulation.lean) connect the actual
  empty source tape to the two fixed detectors.
* [Contact](../../../Rule30/FlareDockContact.lean) proves that changing **any
  single returning head cell**, including the final contact at 21,
  on a diagnostic copy suppresses both alarms forever. The earlier
  history is included. No edit occurs on the ordinary run.
* [Unique](../../../Rule30/FlareDockUnique.lean) shows that no two different
  input and tick pairs have the same entire row through exhaustion.
  The proof uses the rightmost high, which advances one site per
  ordinary tick. The decoder and detectors never search for that edge.

The family remains restricted. The last letter decides whether a
pulse is launched at initialization, and the initial length sets its
distance. The returning pulse is necessary for the alarm, but there
is no construction here for a general queue to initiate the pulse
at an unknown runtime. The movement describes a read-only probe.
Only Rule 30 changes the cells.

```sh
lake build Rule30.FlareDockUnique
python3 -m research flare_dock 3
python3 -m unittest discover -s tests -p test_flare_dock.py
```

The [replay](flare_dock.py) takes a bounded film and compares each
decoded tape with independent cyclic tag execution. A spatial search
that runs out of film raises an error. Only the proofs cover all time.
