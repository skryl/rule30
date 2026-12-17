# A generated 100 interrupts the eleven-tick clock

Watch **site 2** every tick from zero. An ordinary Rule 30 trajectory
repeats `01111011111` until it misses a high. The
[one-cell detector](../flare_heartbeat/README.md) compares with
the bit eleven ticks earlier. The first mismatch is also the end
of the first consecutive pair of zeros in this column.

The sender uses the fixed cyclic program **(10, 100)** and a
[Binary Queue](../../../Rule30/CompassQueueBinary.lean) with 22 ordinary
ticks per strobe. Every command starts and completes at phase zero
of the oscillator. The assigned stop event is the **first write
of the second appendant**. A generated symbol makes that write.
The source can keep running after it.

## Inputs

Take any finite binary word u. Replace every bit a with a0. Add
one of two endings, 1 or 10. For instance, u = 01 gives 00101 or
001010. Let n be the length of u and s its number of ones.

* In both cases each original one writes 10. There are s+1 such
  writes and every one is harmless. Both the count and the
  positions of the earlier writes can vary.
* With ending 1, command 2n+1 sees the **generated** tape
  (10)^(s+1) in phase one. It writes 100, completing the tape
  0(10)^s100. This is the first reserved output.
* With ending 10, the generated tape is (10)^(s+1) in phase zero.
  From then on the source writes 10 every two commands forever.
  The fixed oscillator continues forever with least period eleven.

The word 100 can occur in the initial data. Only an executed
second-rule output counts as reserved. Neither input needs an
intervention, an external sample schedule or additional data
during its physical evolution.

## The common gate and its limit

The initial patch contains a scheduled [Flare key](../flare_focus/README.md).
Both endings of a given u use **one common possible delivery time
T**, the same tap rank, the same east and west cutoffs and the
same 17-bit key. The actual patches differ. The upper half-line
at the terminal tap is advanced by the input age. The finite
lower strip is prepared by inverse evolution against that ray,
so its cells may also depend on the ending.

Write A(k,w) for the Binary age, `2^k (2 body(w)+5)`, with
base-two digits 1+a in increasing significance. Use V for the
initial word with ending 1 and R for 0(10)^s100. The compiler
uses these formulas without running a generated command.

    k = 2n + 2
    K = k + |R|
    T = 22 (A(k,R) − A(0,V))
    pin = 159 + 104 T
    first clock break on ending 1 = 314 + 209 T

The time T grows with the actual append history. For example,
u = 01 gives T = 210254 while u = 10 gives T = 210386. Both
length and output count agree in that comparison. The installer
does know the candidate date and a simple input test predicts the
outcome on this family. This construction leaves open a sender
that waits through an unknown number of possible reporting dates.

At T the high tap releases the packet toward the west. The other
tap leaves the key silent. On that second orbit T lies strictly
inside an ordinary write. The initial age difference is 2^k.
The sender bisects the origin orbit at tap K, where translation
by 2^K strobes always complements the cell. This finds two
opposite values separated by 2^k in K−k comparisons plus endpoint
checks. One common polarity correction makes the reporting bit
high and the quiet bit low.

## Which cell delivers the output?

The two appendant bodies are 4 and 8. On the positive reader
compare the actual output 100 with completing just 10 after the
same generated writer. The latter reference occurs 2^K strobes
earlier, strictly during that writer's command. At the two dates
the full moving rays differ first at rank K, the last data digit.
The ordinary reference parses as 0(10)^s10. It is an earlier
row in the active command, outside the sequence of actual command
boundaries.

Invert just the pin on the positive delivery row. This restores
that earlier reference ray from the pin eastward, invalidates the
100 parse, and the clock now continues forever in its previous
phase. The proof makes no claim about a complete alternative
parse on this edited row. Inverting the same site and time on the
other input causes the clock to break at the positive date.

For the shortest pair the initial tapes are 1 and 10.

| Observation | Ending 1 | Ending 10 |
| --- | --- | --- |
| First ordinary output completed | 374 | 726 |
| Next command completed | 3234, writing 100 | 858, no write |
| Tick 3234 at site 336495 | High | Low, in a write ending at 3762 |
| Site 2 first break | 676220 | Never |
| First break after separate pin edit | Never | 676220 |

## Checked interface

The Lean namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch`.

* [Source](../../../Rule30/CompassQueueFlareDispatchSource.lean) proves the
  two trajectories on all finite u. [Queue](../../../Rule30/CompassQueueFlareDispatchQueue.lean)
  checks the raw header, the actual move duration, every earlier
  parse, the rank and the contact. The moving Queue reader is a
  separate external check with a widening aperture.
* [Payload](../../../Rule30/CompassQueueFlareDispatchPayload.lean) proves
  the rightmost difference and the one-cell edit.
  [Transit](../../../Rule30/CompassQueueFlareDispatchTransit.lean) locates
  the companion in its write and proves unbounded productive moves.
* [Result](../../../Rule30/CompassQueueFlareDispatchResult.lean) proves
  `transmission` at every tick exactly on completion of the first
  reserved write. Its sender predicate includes the key and its
  western background. The fixed detector needs only the local
  clock. Theorems `firstBreak`, `observer`, `running`, `rescue`
  and `forceOther` give its two ordinary and two diagnostic results.
* [Code](../../../Rule30/CompassQueueFlareDispatchCode.lean) packs the
  initial row between a period-143 left exterior and a zero right
  exterior. Its input is the ending selector bit followed by u.
  A high selector adds 1 and a low selector adds 10.

## Reproduce

The simulator can inspect the schedule, compare only the upper
rays, or materialize the whole finite patch. Full light-cone
replay is expensive beyond the shortest pair.

```sh
lake build Rule30.CompassQueueFlareDispatchCode
python3 -m research compass_queue_flare_dispatch 01 --ray
python3 -m unittest discover -s tests -p test_compass_queue_flare_dispatch.py
make orbit_fast
python3 -m research compass_queue_flare_dispatch --replay 1 --through-break
python3 -m research compass_queue_flare_dispatch --replay 10 --through-break
python3 -m research compass_queue_flare_dispatch --replay 1 --through-break --flip
python3 -m research compass_queue_flare_dispatch --replay 10 --through-break --flip
```
