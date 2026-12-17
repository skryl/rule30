# A physical inverter at the shared Veil appointment

The [two-rule table](../../penta/match/README.md) has appendants `00` and `01`.
Tape `10` drains. Tape `01` returns to its initial configuration after
two commands. Both have a generated singleton at the fourth read.
It is low for the halting input and high for the loop.

[Inverter](../../../Rule30/FlareInverter.lean) uses two known western cells to
send the low command to a stationary site-2 alarm. At tick `T` the three
consecutive physical sites ending at `A` contain `1 0 b`. One tick later
site `A−1` contains `1 XOR (0 OR b) = NOT b`. This Rule 30 update feeds
the [Pin](../pin/README.md) receiver. The original contact and all rays to its
east are preserved.

[FlareInverterRead](../../../Rule30/FlareInverterRead.lean) proves that a low
contact causes the first missing high at tick `T + 2 A − 4`. A high
contact keeps the clock intact forever. Intervening at the original
cell reverses the decision.

## Common coordinates, separate western preparations

[MatchDirect](../../../Rule30/PentaMatchDirect.lean) proves both placements.

| Loader | Read tick | Bare read site | Mounted read site | First vertical 00 if low |
|---|---:|---:|---:|---:|
| Initial length supplied | 97,120 | 97,081 | 3,108,082 | 6,313,280 |
| Starts at tick zero | 129,888 | 129,849 | 4,156,740 | 8,443,364 |

[The western support](../../../Rule30/FlareInverterWest.lean) is determined by
the two moving boundary rays **strictly before** the contact. These
histories differ across the inputs. For the supplied-length loader,
both measured strips begin at 2,266,354. They differ in 371,685 initial
cells west of the source ray. The construction still needs a separate
prepared receiver for each input and chosen date.

## What survives on the mounted row

At singleton command `k`, exactly `k+1` positions have ever been
issued. This count only increases, so every earlier mask and head
has an address no higher than `k`. Every earlier boot probe also lies
within the retained rays. The adaptive reader therefore works on the
same translated row with its physical receiver already installed.

* [Retained](../../../Rule30/PentaVeilRetained.lean) preserves every opening.
  [Receiver](../../../Rule30/PentaVeilReceiver.lean) gives both alarm polarities
  and all earlier logical heads.
* [Prior](../../../Rule30/PentaVeilPrior.lean) preserves all earlier mask reads.
  [BootRetained](../../../Rule30/PentaVeilBootRetained.lean) includes the length
  probes from date zero.
* [Past](../../../Rule30/PentaVeilPast.lean) proves that on every generated
  read, the same raw bit already occurred one full period earlier
  on that ray. Opposite results at a common appointment therefore
  cannot have identical strict histories. This rules out one
  sufficient condition for sharing a receiver.

## Raw replay

```sh
make orbit_fast
python -m research flare_inverter
python -m research flare_inverter --full
python -m unittest discover -s tests -p test_flare_inverter.py
```

The default replay reconstructs both supplied-length plates and checks
the moving heads, masks, physical inverter and single-cell intervention.
The larger replay scans every tick of site 2 through 6,313,280 on both
rows and their two intervened variants. The four AVX-512 scans took
about nine minutes in this workspace.

| Input | Four head dates | Masks at 64,352 | Contact | First 00 | With only contact flipped |
|---|---|---|---:|---:|---:|
| 10 | 608, 78,688, 80,736, 97,120 | 01 | 0 | 6,313,280 | None |
| 01 | 608, 864, 80,736, 97,120 | 00 | 1 | None | 6,313,280 |

“None” here covers the entire scan. The proof additionally supplies
permanent clock integrity on the unmodified high branch.

## The exact limit of a periodic moving detector

[Echo](../../../Rule30/PentaVeilEchoWindow.lean) treats the **bare** source,
before any western preparation. Fix a lower ray offset `i`. At tick
`t` the test may use the clock phase `t mod C` and any pattern on
sites `i + t + u + v` at ticks `t + u` for nonnegative `u,v`.
This covers every finite spacetime pattern and even the whole
future east of that ray. The decision is whether a report ever
occurs past a fixed cutoff.

[The threshold](../../../Rule30/PentaMatchEchoClock.lean) on the two Match
inputs, for either loader, is **128 divides C**. Otherwise every
accepted observation occurs arbitrarily late on the other input
at the same phase. Both rows are phases of the same board. Adding
whole dyadic turns compensates for their initial phase difference.
The clocks 11, 13, 26, 143 and 286 all fail.

A 128-tick clock can read an initial input bit on ray −15 at phase
zero. That only distinguishes the two known inputs. The limitation
does not apply to a stationary site, an unbounded westward sweep, an
adaptive reader or a physically modified row.
