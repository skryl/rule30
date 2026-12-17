# A one-site alarm for the first differing record

[Difference.coupled](../../../Rule30/PentaDifferenceCode.lean) connects a
two-rule cyclic tag program to a fixed site on one Rule 30 orbit.
Each record takes two independent bits. **Seven ones followed by two
zeroes at site −7** occurs iff the tag tape empties. Monitoring can
start at tick zero, with no external command clock.

The same receiver and periods work for all lengths. Number records
from zero. If the first unequal pair is at i, three observations
agree at exactly tick **5202 + 6630 i**.

* Site −7 departs from its normal 442-tick rhythm for the first time.
* The word `111111100` ends at that site for the first time.
* The spatial word `0010101101010` appears at −12 through 0 for
  the first time.

The [one-site proof](../../../Rule30/PentaDifferenceBurst.lean) also works
on arbitrary infinite streams of pairs, with the date independent
of every later pair. An infinite stream of matching pairs keeps the
[clock](../../../Rule30/PentaDifferenceClock.lean) intact forever. The tag
claim uses finite tapes.

## The actual writes

Use [Slant](../slant/README.md)'s alternating rules `(10,0)`. For each
pair x,y place the 24 commands on the first line below. After the
last record place a zero, sixteen ones, a zero and eight ones. The
second line is the 18-digit output of a record during the first
sweep. Here s = x + 1 − y.

```text
011110 0x0(!y) 0110101110 0(!x)0y
010010 0^s     0101010010 0^(2−s)
```

The two lengths vary in opposite directions. Digit 9 of the output
is x XOR y. If the whole source word has length N, this digit is
at the head on command N + 18 i + 9. [Word](../../../Rule30/PentaDifferenceWord.lean)
checks the partial writes and the whole first generation.

The [source proof](../../../Rule30/PentaDifferenceSource.lean) lists the
phases of high commands in their FIFO order. A high at phase one
toggles the running output phase. A high at phase zero emits it.
With the final 26 commands as above, the first two lists per record
are as follows.

| Inputs | High phases of the 18 digits | Next high phases |
| --- | --- | --- |
| Equal | 100001 | 1111 |
| Unequal | 101110 | 10 |

Four toggles cancel. Each unequal record toggles once and emits
the resulting phase. For D unequal records, the next list, including
the final commands' contribution, is an alternating run starting high
of length D+2 followed by one copy of its last bit. Slant's exact
band criterion gives a loop for D=0 and exhaustion for every D>0.

## Installation and transfer

[The encoder](../../../Rule30/PentaDifferenceCode.lean) takes the raw tag tape.
It uses only offsets 7 and 23 in each control frame. Below site 90
place the standard 26-site lane, aligned so that the tile immediately
below 90 has packed value `0x1ca53f4`, low bit first. From 90 upwards,
print a 492-site spacer and a 492-site gate per pair. Continue with
the zero pair forever. This gives periods 26 and 984 around a patch
of 984 sites per input pair. The masks are disjoint and every site
depends on at most one input bit. [Plate](../../../Rule30/PentaDifferencePlate.lean)
contains the constants and their kernel checks.

The gate starts at J = 582 + 984 i. At tick zero its sites J+184
through J+186 carry x,0,y. At tick one J+185 is the generated XOR.
Holding all right inputs fixed, the only differences anywhere in
the tick-one row are exactly these cells for changed left inputs.
[Pin](../../../Rule30/PentaDifferencePin.lean) allows simultaneous changes.

Every 18-bit packet is visible on the same run in two ways. Offsets
in each row are in tag order. [Display](../../../Rule30/PentaDifferenceDisplay.lean)
also lists all 24 distinct locations for the raw commands.

| Read | Locations or dates |
| --- | --- |
| Site J+178 | Ticks 1,2,8,11,14,16,21,59,62,77,90,92,97,98,99,108,114,120 |
| Tick 151, offsets from J+151 | 35,38,29,41,18,43,23,37,32,36,31,30,27,34,39,42,26,15 |

On either mismatch the western edge of the gate enters the certified
[Pace](../../../Rule30/HiddenTilePaceHot.lean) pulse state at tick 153, regardless
of all sites beyond that gate. Both matching settings transmit an
incoming pulse in 425 ticks. The spacer also takes 425. Thus the
first unequal record delivers a [pulse](../../../Rule30/PentaDifferenceRoute.lean)
to ray 90 at tick 578 + 850 i. Another 68 + 85 i plain segments
carry it through the western lane to the fixed site. The arrival
tick is always 340 modulo 442. Its normal nine-bit ending
`111111101` loses the last high. The resulting `111111100` occurs
nowhere in the unbroken rhythm.

[Edit](../../../Rule30/PentaDifferenceEdit.lean) proves that replacing the
generated XOR cell at tick one gives the future for the corresponding
changed left input, including that record's entire rewritten packet.
This intervention compares two source inputs. It can change other
digits of the logical packet. [Twist](../twist/README.md) treats a
different intervention that preserves the entire pending suffix.

This construction handles a regular comparison on paired records.
The data are present at installation and all first-generation writes
are parallel. Subsequent tag sweeps are justified by the source
reduction. It leaves open autonomous reuse of the generated packets
as fresh inputs, a general tag alarm and Rule 30 universality.

## Replay

```sh
lake build Rule30.PentaDifferenceCode
make orbit_fast
python -m research penta_difference 011001 010000
python -m research penta_difference 011001 010000 --flip 2
python -m research penta_difference 011001 010000 --flip 2 --flip 5
python -m unittest discover -s tests -p test_penta_difference.py -v
```

The replay follows the actual cyclic tag states and checks all dates
through tick 44982 for these six-record examples. A flip toggles the
indicated record's cell at tick one.

| Flipped cells | First mismatch | First missed beat | Source |
| --- | --- | --- | --- |
| None | 2 | 18462 | Empty after 432 commands |
| 2 | 5 | 38352 | Empty after 428 commands |
| 2, 5 | None | None | Repeated configuration at 427 |
