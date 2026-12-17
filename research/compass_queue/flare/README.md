# A continuously armed return on the cyclic tag queue

Watch **sites −2 through 1 for 0011** at every tick, from tick zero.
The detector has no clock. A stationary contact farther right can
wait indefinitely for its first low input. That event launches a
leftward signal through an otherwise periodic background. The first
0011 follows at a fixed delay for that contact. A permanently high
input prevents the word at these sites forever.

The complete [Queue](../overview/README.md) can run on this board. An
arbitrary finite spacer may separate the contact from any retained
Queue tap. For one family of spacers a literal tap selects permanent
silence or a pulse after arbitrarily many successful waits.

**The missing connection is qualification.** The contact responds
to any low on its two input ticks. An unrelated low can occur even
on a Queue with no commands. The general cyclic tag halt equivalence
still uses the calibrated moving observer.

## One contact

Let B be the following 143-bit periodic word, packed with the lowest
site first.

```
0x85ade5a420fa313a3bdf23c1cdcca43cbe7
```

Choose any integer n ≥ 0 and put a = 9 + 13n. Place B[47 + i − a]
at each site i less than a + 4, with all indices taken modulo 143.
In particular the four cells at a through a + 3 read 0001. **Every
higher site is free.** The unperturbed background advances its
index by 39 per tick, giving time period 11.

The input cell is site a + 3. For each j ≥ 0 its two input ticks are
11j + 10 and 11j + 11. If the first pair containing a zero has index
j, then the first detector hit is exactly at

```
11(j + 1) + 18 + 26n.
```

If no such pair exists there is never a hit. The pair is part of the
physical explanation. Only the four fixed detector cells need to be
observed to receive the signal.

After a successful wait, the entire lower half through site a + 3
returns to its starting values at the next eleven-tick boundary.
A low breaks that return. Of the 2,048 choices of the next eleven
initial bits, 336 pass the first wait. Successive waits use the
actual evolved bits without any resets or replacements.

## Motion through the background

The proof tracks the left half and a set of possible short words at
its edge. At each ordinary tick both values of the next unknown cell
are admitted. Four cells suffice to recognize the return to 0001.
A seven-cell calculation keeps enough information to show that the
return occurs exactly when both input samples were high.

On a failed return, five cells suffice to track a propagating front.
Its boundary moves thirteen sites left in twenty-six ticks. The
moving front and the unperturbed background supply a fixed 0011 when
the front reaches the detector. The first-hit proof excludes the word
at every earlier tick, including the two ticks immediately before
arrival.

An upper contact at a + 143m automatically supplies m lower copies
in its own periodic left half. The upper contact has its first low
in pair j **if and only if** the lower contact has its first low
in pair j + 26m. Neither contact ever sees a low if the other stays
quiet. There is no extra wiring between copies.

## A Queue tap can send the signal

Choose a tap k and a spacer count r ≥ 0. Put the tap at

```
T = 130 + 13n + 143r.
```

Keep the original launched Queue from this tap through the whole
right half in moving coordinates. Put the periodic word up to the
tap, changing just one cell at T − 2 from zero to one. The seven cells
immediately below T now read 0000110.

| Initial tap value | First low pair at a + 3 | First 0011 at sites −2 through 1 |
| --- | --- | --- |
| 0 | 21 + 26r | 26(n + 10 + 11r) |
| 1 | Never | Never |

This holds with any data above T. At fixed n there are consequently
arbitrarily late activations and permanent silence, with the same
contact and detector locations. A high tap enters a stationary
protected mode checked with a nine-cell invariant. A low tap starts
the moving front. The tap in this particular family is read at
installation, so the time of its report is determined by the
placement. The continuously armed contact theorem applies to all
other spacers as well.

A tap at index 3 length(u) + 1 reads a record following a known
prefix u. Relative to the tap on input u, its initial value on input
uv is complemented exactly if v begins with one. This follows from
the dyadic period and the base-eight tape code. A high reference
therefore makes the wired alarm report exactly that record.

## Keeping later commands

The period-143 **left** exterior here differs from Bell's right
exterior. The right side is blank beyond the finite program. In the
moving frame the background index advances by 40 per tick. Each
dyadic Queue offset changes it by a nonzero residue. The five-site
word beginning at phase 24 occurs only once in the period, providing
a finite witness of change even with arbitrary spacer contents.
[Splice](../splice/README.md) and the [phase-zero
calibration](../../../Rule30/WatchHeadSirenOrigin.lean) then preserve every
Queue command on this same orbit. The positions and reference values
of deeper taps may change.

## Physical replay and a false positive

```sh
make orbit_fast
python3 -m research compass_queue_flare --word 1 --steps 2
python3 -m research compass_queue_flare --word 0 --steps 2
python3 -m research compass_queue_flare --rules 1,1 --word 1 --periods 44 --steps 2
python3 -m research compass_queue_flare --word '' --payload '' --ticks 100
python3 -m unittest discover -s tests -p test_compass_queue_flare.py
lake build Rule30.CompassQueueFlareWire
```

The default single empty appendant gives a hit at tick 260 for input
1 and permanent silence for input 0. For rules 1,1 the generated one
reaches phase 1 at tick 12,544 and the word appears at 12,844. The
latter signal is driven by the **initial tap**. Its timing alone does
not demonstrate a response to the generated command.

The final example deliberately omits the one-cell modification and
the spacer. The initial tape is empty, so there is no marked one at
any time. The contact sees its first low pair at index 4 and produces
0011 at tick 73. This is a real physical response and a false positive
for halting. A general solution must keep all non-command traffic away
from the enabled input ticks and deliver the first genuine mark.

## Lean results

All names are under `Rule30.Rotor.Front.Pair.Compass.Queue.Flare`.
The [Python replay](compass_queue_flare.py) checks finite samples
independently. The infinite claims use the kernel proofs below.

| Module | Main results |
| --- | --- |
| [Base](../../../Rule30/CompassQueueFlareBase.lean) | `tick`, `Band.next` |
| [Wave](../../../Rule30/CompassQueueFlareWave.lean) | `Wave.next`, `Wave.arrives`, `Wave.signal` |
| [Gate](../../../Rule30/CompassQueueFlareGate.lean) | `Armed.rearmed`, `Armed.emitted`, `Armed.exact` |
| [Shield](../../../Rule30/CompassQueueFlareShield.lean) | `Socket.protected`, `Socket.silent` |
| [Send](../../../Rule30/CompassQueueFlareSend.lean) | `Socket.sent`, `Socket.exact` |
| [Port](../../../Rule30/CompassQueueFlarePort.lean) | `Armed.aperture`, `Armed.heard`, `Armed.time`, `Socket.wait` |
| [Relay](../../../Rule30/CompassQueueFlareRelay.lean) | `Armed.forward`, `Armed.trace`, `Armed.silence` |
| [Clock](../../../Rule30/CompassQueueFlareClock.lean) | `Base.changed`, `Mount.installed`, `Mount.observer` |
| [Encoding](../../../Rule30/CompassQueueFlareEncoding.lean) | `encoded`, `detector`, `observer` |
| [Wire](../../../Rule30/CompassQueueFlareWire.lean) | `corridor`, `wired`, `delay`, `record`, `sample` |
