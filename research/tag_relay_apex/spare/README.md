# Read a counter flag after both high cells are gone

One stationary site distinguishes four possibilities on the same physical
counter trajectory. The sender might produce no flag, send an intact
`0110`, lose the first high, or lose both highs. The diagnostic samples
are all **after** the intervention. A second detector uses two
raw columns and gives exactly the same result, including when every generated packet is blanked.

The source runs arbitrary cyclic scripts of the
[decrement, hold and increment instructions](../../hidden_tile/holly_apex_retry/README.md).
A step consumes a single tape bit. A nonempty appendant is possible on
one step out of thirteen. A single initialization handles every schedule
of the two interventions below. [Spare.common](../../../Rule30/TagRelayApexSpareResult.lean)
proves exact recovery of the source tape, classification at every tick and
the necessary and sufficient condition for arbitrarily late reports.

## One site, two status bits

On site −871, read two successive bits at offsets 2,075 and 2,076.
Ordinary launches give `10`, intact packets `01`, nicked packets `11`
and fully erased packets `00`. These are the decision bits. To locate
them an observer also checks the ten fixed and 372 additional highs of
[Solo](../solo/README.md) on that same column. The last sample
is at offset 149,101. [Spare.alone](../../../Rule30/TagRelayApexSpareSolo.lean)
proves the one-site result at every start, including equality with the
two-site test below for each damage class.

## Two-site cross-check

Each visit takes 541,678 ticks. All offsets in the table are relative
to a candidate visit start. At offset 2,066, sites −877 through −874
carry the four-cell word produced by Rule 30. The intervention can
clear site −876, both −876 and −875, or neither.

| Emission | After the edit | −871 at 2,075 | −884 at 2,104 | −884 at 2,115 | Incoming phase on the return |
| --- | --- | ---: | ---: | ---: | --- |
| No flag | 0000 | 1 | 1 | 0 | Original |
| 0110 | 0110 | 0 | 1 | 1 | 5 |
| 0110 | 0010 | 1 | 0 | 0 | 5 |
| 0110 | 0000 | 0 | 1 | 0 | 6 |

These three readings describe the decision after alignment. To find
the start, the [Rescue clock](../rescue/README.md) checks nine
fixed highs and 372 further highs on −884. The full test slides over
every start time, including windows straddling a visit boundary.
The reported date is the start of the matching window. The readout
must wait for its final sample. [Spare.reported and classified](../../../Rule30/TagRelayApexSpareDetect.lean)
prove the verdict without a supplied visit index.

The [other edit](../../hidden_tile/holly_apex_clear/README.md) clears +175 at
offset 541,271. It suppresses the next pending launch. A flag whose
launch was suppressed produces no report at either station.
After the queue empties the two-site reports recur arbitrarily late
**iff** infinitely many enabled launches escape the preceding output
clear. No survival condition on packets in flight is required.
With both edit schedules disabled, [physical](../../../Rule30/TagRelayApexSpareResult.lean)
specializes to ordinary Rule 30 from a common periodic encoding.

## Why phase six is free

A completely erased flag enters the return with the same delay as
phase six. An unmodified counter uses all sixteen labels over the
course of a script, so blindly identifying phases five and six would
corrupt ordinary data. At each cursor there is a
[vacant display label](../../../Rule30/TagRelayApexSpare.lean), independent
of the input. Exchange that label with display value 6 before
encoding. At cursor zero the spare is 12. With cursors 1 through 12
the spare is (24 − cursor) modulo 13 for D and H. For I use 14 at
cursor 1 and 13 − cursor thereafter. This leaves 13 (pending) and
15 (emitting) unchanged. The incoming table now treats phase six
exactly like phase five.

[Cross](../../../Rule30/TagRelayApexSpareCross.lean) returns both messages
to the same program entry. [Run](../../../Rule30/TagRelayApexSpareRun.lean)
restores the whole western continuation and composes the second edit
on the actual row. [Edit](../../../Rule30/TagRelayApexSpareEdit.lean) verifies
every local step, including the generated four cells before the clear.
[Data](../../../Rule30/TagRelayApexSpareData.lean) decodes the current tape
from the four register taps at offset 662 and the known program cursor.
Use the inverse exchange when reading a zero head. The old −641 tap
alone no longer has that meaning at every cursor.

## Compare three readings on one run

The [all-open D,I script](../../../Rule30/TagRelayApexSpareExample.lean)
empties from input value zero after 13 pops. Suppress p launches,
clear both highs on the next q packets, then clear just the first
high on the next r. All three burst lengths are arbitrary.

| Readout | First matching start |
| --- | --- |
| Both columns, all three statuses | 541678 × (13 + p) |
| −884, intact or nicked | 541678 × (13 + p + q) + 2104 |
| −884, intact only | 541678 × (13 + p + q + r) + 2109 |

The [native replay](tag_relay_apex_spare.py) starts at the final D
pop and runs through four subsequent I pops. Both input values use
the same western program. With one suppression, one complete loss and
one nick, input 0 produces reports at starts 1,083,356, 1,625,034
and 2,166,712. The original one-site tests find only the nick at
1,627,138 and the intact word at 2,168,821. Input 4 remains silent.
Each replay observes 2,315,814 consecutive ticks of both columns,
checks the actual initial phase of each visit and inspects the high
cells before toggling them. It compares both classifiers for every
complete window.

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_spare
APEX_SPARE_FULL=1 python3 -m unittest discover -s tests -p test_tag_relay_apex_spare.py -v
lake build Rule30.TagRelayApexSpareExample
```

This counter family stores at most 25 source bits. Its causal loss
tests and cyclic source equivalence leave unbounded storage open.
