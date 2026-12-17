# Drift · a moving head can reach the fixed alarm on every lap

A single Rule 30 orbit repeatedly generates `01`. Its queue reader moves east at one site per tick. **Changing one generated bit on any lap makes the tape empty and reaches the same stationary detector, however far the head has travelled.** One tick after the first change, exactly one cell of the whole row differs. Change that cell back and the live orbit resumes with no lasting effect anywhere.

The [six-beat cutoff in Duet](../../quick_stop/cadence_duet/README.md) is absent in this experiment. Drift uses the same cyclic tag rules `(0, 01)` on a different background and with different timing. The exact late changes are diagnostic interventions. The autonomous input family still has only four tapes. Making a running program choose arbitrarily late releases remains open.

## Four autonomous inputs

Start from the [Flare](../flare/README.md) periodic row on both sides. In Flare notation its bit at site i is `bit(38+i)`. For input ab write b at site 597 and 1−a at 598. Leave every other site unchanged. There is no runtime intervention in these four experiments.

| Input | Tapes at commands | First empty tick | First 00 at site 2 |
| --- | --- | ---: | ---: |
| 00 | 00 → 0 → ε | 286 | 1194 |
| 01 | 01 → 1 → 01 → 1 → … | Never | Never |
| 10 | 10 → 00 → 0 → ε | 287 | 1194 |
| 11 | 11 → 10 → 001 → 01 → 1 → 0 → ε | 858 | 1194 |

**Watch only site 2 at every tick.** It repeats `01111011111` until a high goes missing. The first double zero ends at that tick. This detector needs no location, length or start signal from the queue.

The three positive inputs all report on the same date. An OR gate in the [Mill socket](../../../Rule30/CompassQueueFlareMillSocketRead.lean) responds to the initial defect and sends the westward signal. The signal is already travelling before the tape empties. The equivalence between exhaustion and the physical alarm on the four inputs does not imply that the empty state itself sends the signal.

## How to read the moving computation

Start reading on tick zero. At each contact, read site 2 and four moving sites. For tick t set `s = 597+t`. Take the bits at s−13, s−11, s and s+1 as W, X, B and A. Combine them as `K = W + 2X + 4B + 8A`.

The current level of site 2 supplies the phase. On a low, wait **one tick** after the command. On a high, wait **285 ticks**. Stop reading at ε. The following table uses juxtaposition for concatenation and ¬ for complement.

| Site 2 | K | Tape |
| --- | --- | --- |
| 0 | 11, 15, 3, 7 | (¬A)B |
| 0 | 4 | WXB |
| 0 | 0, 6 | B |
| 0 | 10, 5 | ε |
| 1 | 8, 12, 14 | (B AND ¬X)X |
| 1 | 4, 0, 13 | ¬B |
| 1 | 10 | ε |

Each nonempty command deletes the first bit. A one at low phase appends 0. A one at high phase appends 01. Both phases leave the tail alone on zero. The [readout proof](../../../Rule30/CompassQueueFlareDriftRead.lean) matches all actual rows through emptiness and all commands forever on 01. This is an external moving reader. Site 2 provides timing information to the reader. No simultaneous physical control line from site 2 to the head is assumed.

## Testing the channel at any distance

The ordinary live input 01 is the undisturbed periodic medium. On lap n, tick `T = 286n`, the pair is 01. At T+1 the singleton is 1, writing a fresh 01. No part of the original pair remains on the next lap.

* On a separate copy, invert B at **site 597+T on tick T**. This changes 01 to 00. The next command reads 0 and the tape empties at T+286.
* Alternatively, leave the pair intact. Invert B at **site 598+T on tick T+1**. The resulting whole row agrees with the first copy from that tick onward, including the empty tape and all future detector samples.
* Make both changes. The entire row agrees with the original live orbit again on tick T+1. Site 2 stays in phase forever.

Either single change produces the first double zero at **1194+858n**. The head advances 286 sites per lap and westward travel adds 572 ticks. The formula holds for every n with no change to the initial live row or alarm location.

| Lap | Singleton site | Singleton tick | Empty | First double zero |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 598 | 1 | 286 | 1194 |
| 1 | 884 | 287 | 572 | 2052 |
| 29 | 8892 | 8295 | 8580 | 26076 |

## A repeatable read and restore test

Choose any sequence of data bits. On each lap use both changes for zero and neither for one. Before the second change, the next singleton physically holds the chosen value in complemented form. The original row is restored one tick after every write. This controlled test works for an infinite sequence, and the alarm stays quiet throughout. The only external actions allowed by the [stream recurrence](../../../Rule30/CompassQueueFlareDriftStream.lean) are the indicated single-site changes.

After any such prefix, omit a restoration to send the alarm. Alternatively load any of the four initial pairs at the current moving position. The [release proof](../../../Rule30/CompassQueueFlareDriftRelease.lean) verifies the whole subsequent tag trajectory and its alarm. The controlled register stores one bit for one tick. It does not supply an unbounded autonomous queue.

## Reproduce

```sh
make orbit_fast
python -m research compass_queue_flare_drift 11
python -m research compass_queue_flare_drift 00 --bits 11111111111111111111111111111 --child
python -m research compass_queue_flare_drift 01 --bits 010010
python -m unittest discover -s tests -p test_compass_queue_flare_drift.py
lake build Rule30.CompassQueueFlareDriftResult
```

The [replay](compass_queue_flare_drift.py) checks finite light cones. [Result](../../../Rule30/CompassQueueFlareDriftResult.lean) proves the stream, the full-row exchange and every lap of the moving channel.
