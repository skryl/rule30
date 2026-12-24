# A fixed physical residue table for all two-counter programs

The [four-contact return](TWIN_GATED_BUNDLE_CHAIN_CHARGED_ROUTE.md)
works directly with the repository's existing 719-label two-counter
interpreter. Its program is encoded by the punches on the western
periodic extension. The observer uses the same scan and contact rules
for every table of the same dimensions.

For a counter machine with `L` labels, label `s`, and counters `x,y`,
the input integer is `L·2^x·3^y + s`. The modulus `d=6L` encodes both
the label and the lowest base-six digit. The general nonhalting row
has form `(a,b)` with `b<a≤3d`. Choosing `G=3d²+3d+2` gives every
opcode and payment enough space, including the identity continuation
of a halt. No distinguished final label or reserved extra branch is
required.

| Fixed interpreter parameter | Exact value |
|---|---:|
| Labels | 719 |
| Residues | 4,314 |
| Physical slots in the repeating program | 8,628 |
| Width G | 55,844,732 |
| Western period, cells | 21,816,705,755,327,184 |

The listed period is sufficient and need not be minimal. The common
east background is all zeros. Only a finite input patch changes.
These sizes are mathematical parameters. No replay of the full period
is claimed.

- [ChargedCounter](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedCounter.lean)
  proves the fit, configuration invariant and halt equivalence at
  arbitrary counter states.
- [ChargedFilm](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedFilm.lean)
  proves the exact patch, period and eastern blank tail.
- [ChargedFixed](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedFixed.lean)
  specializes the construction to one background and all programs
  and inputs. It reuses the [fixed interpreter](../../../Rule30/DoubleRelayBobbinUniversal.lean).
- [Arithmetic tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_charged_counter.py) check the
  widths and the five possible nonhalting multipliers independently.

The equivalence concerns a Rule 30 row observed by moving probes.
They contribute timing logic and their separations are unbounded.
Encoding the table physically removes external instruction lookup.
It leaves open whether Rule 30 can perform the observations itself or
signal termination by a local pattern without probe steering.
