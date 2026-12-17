# Three writes through the same Rule 30 site

Use the ordinary Apex launch with the register at site 0. A generated
bit at **site 42,512** is readable and replaceable once per visit,
starting at tick **440,031**. Visits take **541,959** ticks. With one
fixed first-in, first-out program, any three bits entered on successive
visits can be read back in order at the same site, starting three visits
later. The two intervening writes do not disturb the first bit.

In the ordinary orbit the bit comes from the register itself. The
comparison experiment changes only that one physical cell at each
selected date, after reading it. Neither the initial register nor the
western control tape changes between experiments.

## One read selects an arbitrary table entry

A mark has three bits, numbered from the low end. Put mark `m` in the
[Apex phase](../../../Rule30/TagRelayApexPinLand.lean) at entry `m` of
`[0,3,10,8,11,9,15,12]`. The pin normally presents the low bit.
A single 8-by-2 table specifies any of sixteen output phases for each
pair of a mark and a pin value. In particular each entry can select
another mark for the next visit.

| Tick within visit | Site | Operation |
| ---: | ---: | --- |
| 0 | 0 | Begin with the Apex shell, with no eastern guard |
| 440,031 | 42,512 | First bit of the 38-site Cross message |
| 440,252 | 42,410 | One of sixteen distinct Holly Four shells |
| 541,516 | 170 | Complete the moving sixteen-state table |
| 541,959 | 0 | Return the chosen Apex phase and release the western continuation |

A [common landing](../../../Rule30/TagRelayApexPinLand.lean) with key 6423
and sixteen spins of 431285 turns the sample into a second operand.
Reading either pin value on each mark yields all sixteen labels exactly
once, as proved by `Pin.pair` and `Pin.onto`. All other cells of the
38-site message stay as generated. The proof also checks the two choices
on the eight unused starting phases.

[Pin.result](../../../Rule30/TagRelayApexPin.lean) applies the table to the
written bit. `Pin.ordinary` proves the unedited result on the very same
board. Only the table and the requested continuation determine the
western commands. The [moving compiler](../bridge/README.md)
uses exactly 16−r merge keys for a table of rank r. This count is
[optimal](../../../Rule30/TagRelaySixteenSwitchRank.lean) among programs built
from its spin, key and wide operations. This lower bound concerns the
number of destructive merges alone.

## Reuse through later visits

[Serial.resume](../../../Rule30/TagRelayApexPinStream.lean) proves the transfer
for arbitrary streams of register updates, under arbitrary choices to
leave the pin alone or replace it. `Serial.one` identifies the unique
changed site when a replacement differs from the generated value.
`Serial.raw` identifies the unedited stream with the Rule 30 orbit.

For the queue, choose `m/2 + 4*b` with integer division and sample
`b`. The low bit leaves first and the new bit enters at the high end.
`Serial.feedback` proves that the entered bit becomes the ordinary
sample at visit n+3, regardless of any other replacements. In
`Serial.fifo_three`, stop editing after the first three visits. On
the resulting row, ordinary evolution yields the three bits in order
at times 440,031, 981,990 and 1,523,949. Without edits the same
three bits circulate forever.

The queue here holds three bits. The infinite western command sequence
is determined by the supplied tables. A finite western interval has an
effective construction from finitely many visits by `Serial.stencil`.
Eventual periodicity of that background and storage of an arbitrarily
long generated queue remain open.

## Replay

```sh
lake build Rule30.TagRelayApexPinStream Rule30.TagRelaySixteenSwitchRank
make orbit_fast preload_fast
python -m unittest discover -s tests -p 'test_tag_relay_apex_pin.py'
APEX_PIN_FULL=1 APEX_PIN_BURST=1 python -m unittest discover -s tests -p 'test_tag_relay_apex_pin.py'
python -m research tag_relay_apex_pin 3 --visits 6 --flip 0 2
```

The [short checks](../../../tests/python/tag_relay_apex/test_tag_relay_apex_pin.py) cover all
32 landing cases and arbitrary dual tables. The larger checks use one
physical light cone per run. Mark 3 starts with low-to-high bits
`1,1,0`. Flipping visits 0 and 2 should yield the six successive
readings `1,1,0,0,1,1` on the same column. The last command releases a
chosen western suffix.
