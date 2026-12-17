# Moving queue and fixed alarm on the same orbit

The [Forest](../forest/README.md) family now has a moving Binary Queue
parse at every command, including the first empty command. The
[simulation](../../../Rule30/FlareMountSimulation.lean) links those precise
rows to the source configurations. **One stationary detector**
sees `00` vertically at site 2 if and only if the queue empties.
The spatial detector sees `0011` at sites −2 through 1 one tick later.
Neither detector needs a command number, clock or moving reader.

This works for all inputs when every appendant length is divisible
by the number of phases. The program then admits a finite graph
test. The two mechanisms share literal input cells and evolve on
one ordinary Rule 30 orbit. The alarm relies on that graph and a
reserved late pulse. It does **not** yet receive a message from
a newly empty arbitrary queue.

## Two runs

Both programs have two phases and start with tape `1`. The second
appendant is empty. The times below are ordinary Rule 30 ticks.

| First rule | Moving tape at successive launches | Site 2 first double zero |
| --- | --- | ---: |
| `10` | 1 at 0, 10 at 68, 0 at 76, empty at 124 | 44,083 |
| `01` | 1 at 0, 01 at 84, 1 at 108, 01 at 444, … | Never |

In the first row the original high generates a high for phase one
and a low for phase zero. Neither writes anything. In the second
row the generated high returns to phase zero and the cycle repeats.
The moving read takes longer on later repetitions.

## Placement

Write p for the program. In the aligned certificate the program q
used by the alarm is p itself. The proofs permit a separate mask
program q in order to state exactly which facts about the source
are used by the detector.

1. Use the [Forest bound](../../../Rule30/FlareForestTime.lean) K on finite
   runs of q for an input of length n. Put h equal to half the
   total appendant length of p, rounded up. The moving header period
   P is 2 raised to h plus the bit length of h, counting one bit for zero.
2. [Extend](../../../Rule30/FlareMountPad.lean) the alarm field with a whole
   number of cycles of blank pins. Use the phase count of q times
   the ceiling of P · 5 · 2ᴷ / 572 blank pins. They preserve the mask
   and move the alarm's pulse farther east. If L is the Forest bound
   for this extended width, then 572L ≥ P · 5 · 2ᴷ.
3. [Place](../../../Rule30/FlareMountClock.lean) the concatenated raw
   appendants of p immediately after the Forest field and continue
   east with zeros. The period-143 western exterior stays fixed.
   Each input bit has one literal pin. The [initial age](../../../Rule30/FlareMountCode.lean)
   of the moving reader is recoverable from those pins.
4. [Read](../../../Rule30/FlareMountRead.lean) in coordinates x+t at tick t.
   At command j with tape v, the elapsed ordinary time is
   P · (age(j,v) − age(0,w)). The input is w. The age is
   2ʲ · (5 + 2 · body(v)), where body reads the binary symbols as
   digits one and two, least significant first. An empty tape has
   body zero. The list of rule lengths configures the moving reader.
   The rule bits themselves recur in the moving header.

## Proof boundary

[Track.only and Track.advance](../../../Rule30/FlareMountTrack.lean) prove
that the actual moving band at each reached command has one parse,
and each live command has one positive duration. A separate proof
is required to tell when a command has been reached. An isolated
parse on an arbitrary tick need not be a command.

The [timing argument](../../../Rule30/FlareMountTime.lean) uses a sufficient
condition called Sound. Whenever q enables a pulse, p must empty
within K steps. Thus even the last parse has occurred by tick
572L. The [fixed detector](../../../Rule30/FlareMountAlarm.lean) first sees
the vertical and spatial signals at ticks 572L + 39 and 572L + 40.
On every suppressed input a shield preserves the clock forever.
Completeness requires q to enable the pulse on every halting input.
For aligned p the Forest classification proves both conditions.

These are potentially enormous patches. The finite numerical check
below separately indexes a moving band by low age bits, reads
the live Rule 30 cells and raw header at each launch, compares
the resulting tapes with an independent literal queue, and scans
the fixed detectors on every tick through the proposed report.
The infinite quiet guarantee comes from Lean. Only the replay tool
limits patch size and band enumeration.

```sh
lake build Rule30.FlareMountSimulation
make orbit_fast
python3 -m research flare_mount 1 --rules 10,
python3 -m research flare_mount 1 --rules 01,
python3 -m unittest discover -s tests -p 'test_flare_mount.py'
```
