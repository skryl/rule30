# Bell on one clock

[Three readings at one site](../../compass_bell/trio/README.md) can tell a marked
one, a marked zero, an ordinary one, an ordinary zero and an empty
tape apart. **When should we read?** Here is a receiver for every
marked cyclic tag program and every input. All of its sensors see
only the current row. It starts after 32 ticks without measuring the
input or surveying the initial tape.

On the four-entry program `1,,,` with entry 1 marked (counting from
zero), input `1` makes the first command append a new one. The
second command consumes the written one. The receiver sees the
following on a direct compact replay.

| First sample at tick | Physical site | Next three bits | Action |
| ---: | ---: | --- | --- |
| 53 | 62 | 011 | Read one and start the first command |
| 2,881 | 2,890 | 000 | Ignore this internal end of tape while timing a write |
| 1,674,023 | 1,674,032 | 100 | Report the marked one |
| 1,809,205 | 1,809,214 | 000 | Report the empty tape |

The first bit of each triple is the actual NOR output. The column
does not move during the reading. The first tick and site change
between readings. Taking a fourth bit without tracking the
instructions still gives [false positives](../../compass_bell/trio/README.md).

## What the receiver uses

* A pair of adjacent cells moves left or right one cell per tick.
  A second pair, the [scout](../scout/README.md), can start at the
  moving source every 32 ticks. It travels left until failure or
  contact with the first pair. The main pair can restart at the
  source after a write.
* A sensor near the source reads a three-tick column. The trigger
  uses the command parity and the number of left steps modulo 26.
* A signed walker can move by one site per tick or wait. It tests
  for a return to its own origin. It does not sense the cells.
* A shared finite controller knows the fixed table and terminal
  payload. It remembers the command slot, a second slot during a
  scan, the unissued part of one production and finite timing data.

This costs one persistent pair, one temporary pair, a column and
one unbounded timing position. There is no need to move through
an arbitrarily long portion of one frozen row, as in the
[previous synchronized receiver](../../compass_bell/sync/README.md).
The pair resets, scout launches and immediate communication across
arbitrary distances are external. **Rule 30 evolves untouched.**
This proves an exact observation result under those assumptions.
Removing the external timing and control is still open.

## Finding the next opening

Write O for the initial age in the common Bell orbit. The proof
describes a reading by coordinates t and h. Its physical time is
32t + h and its age is s = O + t. The receiver never needs these
integers. The first reading starts with t = 1 and h = 0.

A probe follows `01` west. It remembers which cell ended that
run and turns east. From the source each later scout sees the
current run. A successful meeting means the new run is strictly
deeper. On legal inputs the first success advances the age by
g = 2^v₂(s), the largest power of two dividing s. The older run
sets the lag h of the new opening. Counting east ticks modulo
416 gives g modulo 13. Repeat until the residue is 1 or 12 to
pop exactly one digit.

A column can be read in parallel. Wait 20 − h modulo 26 for an
even command and 6 − h modulo 26 for an odd command. At the end
of this wait take the three readings on the following three ticks.
Every result arrives within 28 ticks. No probe completes before
32 ticks. An empty real reading ends the run. Otherwise the head
bit determines the production and the slot advances once.

## Paying for an append

For each bit to append, read through the surviving tape using a
copy of the slot. No internal column produces a report. Keep
whether the first scan reading was empty and the final slot.
These select the constant M from the [Bell cadence](../../compass_bell/duet/README.md)
for this bit. Write k for the end index, C for the least power
of two above 13 + 26z for payload z, and H = 64^k C.

From the empty contact use a fixed number of probes depending
only on z to reach H. **Always take one more probe to 2H.** This
makes the empty reading available before the timing speed changes
even if the contact is already at H. Payload 157 gives that case.
Now take one final probe from 2H to 4H. It takes exactly 64H east
ticks, with possible west ticks as well.

Set Γ = 128C. The walker's signed credit starts at zero.

| Stage | West tick | East tick |
| --- | ---: | ---: |
| Real pop | +Γ | 0 |
| Scan and alignment through 2H | +Γ | +Γ |
| Final probe | +Γ | Γ − M |

During the return add Γ per tick until the credit reaches zero.
A physical walker holds the integer quotient by 64Γ. The finite
controller holds the remainder. Each increment changes the
quotient by at most one.

If the survivor opening has nominal tick T, the initial credit
is Γh, compensating for arrival h ticks late. The desired age
increase for a write is Δ = 64^(k−1) M. Since M · 64H = Γ · 32Δ,
the total discount cancels the credit exactly at T + 32Δ.
The probe finishes before this date, so a return from a negative
position finds it without a deadline. Restart the pair at the
source and repeat for any other bits. An empty production needs
no return.

## Verification

Lean proves the invariant for every command. The actual columns
at real visits give exactly the corresponding source statuses.
Consequently eventual `100` at real visits is equivalent to a
marked one, and eventual `000` there is equivalent to empty tape.
The same theorem applies to the packed program installation. Even
then the controller uses the fixed program parameters.

[Contacts](../../../Rule30/ForwardBellFlight.lean) ·
[First success](../../../Rule30/ForwardBellProbe.lean) ·
[Reading](../../../Rule30/ForwardBellRead.lean) ·
[Scan timing](../../../Rule30/ForwardBellScan.lean) ·
[Speed bounds](../../../Rule30/ForwardBellRate.lean) ·
[Return](../../../Rule30/ForwardBellTrip.lean) ·
[Writing](../../../Rule30/ForwardBellWrite.lean) ·
[Invariant](../../../Rule30/ForwardBellState.lean) ·
[Visit correspondence](../../../Rule30/ForwardBellVisit.lean) ·
[Both directions](../../../Rule30/ForwardBell.lean)

The [replay](forward_bell.py) advances Rule 30 one tick at a time
on a finite strip with its exact periodic extension. A separate
native light-cone runner checks every observed window from the
master seed, including the 47,569 windows of the first example.
The budget and strip width limit the experiment only.

~~~sh
lake build Rule30.ForwardBell
make orbit_fast
python3 -m research forward_bell --verify
python3 -m unittest discover -s tests -p test_forward_bell.py
~~~
