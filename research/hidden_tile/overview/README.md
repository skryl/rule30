# A hidden tile and a single launch cell

One changed cell sends a front west through three 26-cell tiles every
68 ticks. A hidden bit waits at the other end. The stationary detector
tests **1111111 at sites −6 through 0 on every tick**. It reports exactly
once if both the launch cell and the hidden bit are one. Otherwise it is
silent forever. The distance can be arbitrarily large.

[Station.verdict](../../../Rule30/HiddenTileAlarm.lean) proves the exact tick for
every length and all four pairs of inputs. Both bits are installed in the
seed. The lower receiver is calibrated to the carrier length. The
detector is always enabled, but the compiler knows the possible contact
time. This leaves the unknown-time cyclic tag halt problem open.

## Physical layout

Let m ≥ 1 be the number of triples. Write T = 68m + 32. The patch starts
at −4T−8, contains 282m+158 bits and has a period-two left tail and a
period-26 right tail. In increasing site order, the two tile words are

~~~text
0   00101111110010100101001110
1   00101111110010100101001101
~~~

Their least-significant-bit-first encodings are 0x1ca53f4 and 0x2ca53f4.
The two physical inputs can be changed independently.

| Input | Initial sites | Meaning |
| --- | --- | --- |
| Launch | 10m+7 | A single bit on a zero tile |
| Hidden label | −68m−6, −68m−5 | 10 selects zero, 01 selects one |

The cell counts, tails and intervening bits agree on the four rows.
The [installation proof](../../../Rule30/HiddenTileInstall.lean) gives the exact
sets of differing sites. A one-shot gate of this form cannot establish
universality. The [alternating left tail](../../project/proof_plan/README.md) gives a
computable bound on stationary observations.

## How the bit reaches the detector

In the frame moving right, a ray at r reads physical site r+t. The
update at r uses the first cell at r+1 and its OR with the cell at r+2
to control everything below the pair. The [idle theorem](../../../Rule30/HiddenTile.lean)
proves that any arrangement of the two tile words returns after 17
ticks in this frame. Each tile presents the same effective pair to
the lower rays throughout the cycle.

An active launch disturbs that clock. The [checked front](../../../Rule30/HiddenTileWire.lean)
passes three tiles westward in 68 ticks, a decrease of 78 in ray
number and ten in physical site. It reaches the hidden tile at tick
68m. The tile is still intact at sites −30 through −5. Its low
interface continues to agree with the idle clock for another nine
ticks. The [readout](../../../Rule30/HiddenTileGate.lean) then takes 23 ticks.
The site at 0 now holds the AND of the two inputs. Without the
launch the [dormant proof](../../../Rule30/HiddenTileDormant.lean) keeps the
label behind the same idle interface.

The [prefix certificate](../../../Rule30/HiddenTileCheck.lean) has 9,335
records over 68 stages and 16,339 leaves checking successor prefixes.
Every branch tests an additional bit of the actual row. Every leaf
proves the next prefix using ordinary Rule 30 with all higher bits
unrestricted. The [checker](../../../Rule30/HiddenTilePrefix.lean) has no
supplied boundary values. The kernel checks every branch.

The [lower patch](../../../Rule30/HiddenTileRewind.lean) is computed backwards
once from the length and the idle pair. It prepares ones on sites
−7 through −1 and an alternating tail at the contact. This inverse is
common to all four inputs. During the run there are no changes,
launch instructions or extra wires. The [exclusion proof](../../../Rule30/HiddenTileBefore.lean)
uses the absence of seven consecutive ones from the idle carrier, a
checked view of the gate, and the effect of seven ones on the following
tick. After the contact the stripe [pins](../../../Rule30/HiddenTileStation.lean)
sites −6 and −5 to 01 from the third tick onward.

## Replay

~~~sh
lake build Rule30.HiddenTileAlarm
make orbit_fast
python3 -m unittest discover -s tests -p test_hidden_tile.py
python3 -m research hidden_tile --triples 3 --scalar
python3 -m research hidden_tile --triples 100 --extra 1024
~~~

The [runner](hidden_tile.py) tests all four seeds on full light cones.
The optional scalar comparison checks the stationary samples and the
hidden tile against the unpacked three-neighbor implementation. For
m = 100 the AVX-512 replay through tick 7,856 reported once at tick
6,832 on the double-one input. The three other rows had no hits.
Those are finite replays. The Lean proof has no observation horizon.
