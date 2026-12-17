# A one-cell flag carrier with a stationary receiver

Watch site 0 on **every ordinary tick**. Report the time word
`00111`. An arbitrary finite tape of ordinary bits and controls
passes this sensor. Every control produces exactly one report.
No other tick starts that word, even across packet boundaries.
All inputs have the same period-48 backgrounds.

The flags in this transport experiment are supplied in the patch.
A [Guard](../overview/README.md) command that writes its first control
would need exactly **one cell** to add that control to an already
transported surviving tape. We have not connected the live Queue
to that cell. The transport moves east at speed one. A western
receiver for a queue moving away from it would need another path.

## Two independent channels

A packet has 48 cells. Its eastern 24 encode a flag and its western
24 encode a data bit. The low bit in each integer is at the eastern
end. Place packet n at sites −48n−47 through −48n.

| Channel | 0 | 1 |
| --- | --- | --- |
| Flag | 0xa6d29a | 0xa6d29b |
| Data | 0x4a69b4 | 0x4a6929 |

Every unused packet carries two zeros. In the frame moving one
cell east each tick, the complete row returns after 12 ticks for
**every arrangement**. The neighboring packet always presents
the same two boundary bits. The kernel checks all four packet
states at every internal offset and clock phase.

* The flag is a literal bit at site t−48n whenever t is a multiple
  of 12. Changing this flag changes no other site at that instant.
* At absolute site 0 a high flag starts `00111` at tick 48n+9.
  The independent data bit is read there at tick 48n+24.
* A station farther east by 48m cells receives the same alarm
  48m ticks later. Every test begins at time zero.

[Carrier](../../../Rule30/CopperGuardCarrier.lean) checks the motion.
[Read](../../../Rule30/CopperGuardCarrierRead.lean) proves the all-time
report and data rule. [Write](../../../Rule30/CopperGuardCarrierWrite.lean)
compares two histories differing on one cell at any twelfth tick.
[Install](../../../Rule30/CopperGuardCarrierInstall.lean) proves the fixed
exteriors and the report criterion on finite streams.

## The contact with free exteriors

At any time consider the 19 cells from −13 to 5. Pack these in
increasing order from the low bit. If they read `0x49652` there
is no report starting in the next twelve positions, including the
present one. If they read `0x4b652` the only report in that window
starts at offset 9. The two words differ just at site zero. The
sites outside the interval are entirely unrestricted for this test.

[Port](../../../Rule30/CopperGuardCarrierPort.lean) computes the first
fourteen center samples for both cases and all 256 possible eastern
continuations of the relevant finite cone. The complete carrier
produces these contacts every 48 ticks. The local test alone gives
no guarantee about times beyond its stated window.

## Retaining a full Guard tape

Two packets per address distinguish the ordinary symbol zero from
unused space. The second packet always has its flag low.

| Symbol | First flag | First data | Second data |
| --- | --- | --- | --- |
| Unused | 0 | 0 | 0 |
| Ordinary b | 0 | 1 | b |
| Control | 1 | 0 | 0 |

[Tape](../../../Rule30/CopperGuardCarrierTape.lean) proves injectivity,
recovery at every address and the exact report dates 96n+9.
[Append](../../../Rule30/CopperGuardCarrierAppend.lean) relates this encoding
to the marked four-pop Guard transition. With k surviving symbols
the only changed physical site at any twelfth tick t is t−96k.
It changes from zero to one. All k symbols remain readable.
The unmarked survivor stream never reports.

These are ordinary runs on two different installations. A diagnostic
edit on their one differing cell at such a tick selects the other
continuation. The date and address of the live write are still
unknown to an autonomous sender.

## Replay

```sh
lake build Rule30.CopperGuardCarrierAppend
make orbit_fast
python3 -m research copper_guard_carrier
python3 -m unittest discover -s tests -p 'test_copper_guard_carrier.py'
```

The [native replay](copper_guard_carrier.py) sends flags `0010011`
alongside data `1010010`. Reports begin at ticks 105, 249 and 297.
On diagnostic copies a single change at each tested position of
the first high's ray removes only the report at 105. The
[tests](../../../tests/python/copper_guard/test_copper_guard_carrier.py) also cover all packet
junctions, later stations and both values of the 19-cell contact.
