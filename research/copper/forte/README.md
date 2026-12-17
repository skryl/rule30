# Contact and reception during the next compiled write

A single [width-based installation](../../../Rule30/CopperForteDate.lean) handles
every pair of nonnegative counters in the standard Script compilation of
[Mirror](../../../Rule30/DoubleRelayBobbinTrackMirrorCounter.lean). The comparison is
the same one used in [Scale](../scale/README.md). The new result locates
**both physical contact and stationary reception inside the same live
write** on the two possible counter orders.

Call the selected phase-five command K. Its raw Rule 30 head equals
the indicator of X ≤ Y. The high branch appends the interpreter's long
rule, and the low branch only pops. Seven commands later, both orders
execute phase four on a high. Their tapes at that point have the same
length L. That command appends twelve bits and increases length by eleven.

| Source command | Physical events |
|---|---|
| K | Generated head controls the phase-five write |
| K+7 | Both branches enter the phase-four write. Contact at T, spatial report at 259T+331, missed beat at 259T+332 when X ≤ Y |
| K+8 | Next launch, strictly later than those events |

If X > Y the fixed sites 0 and 1 never show `01`, and site 0 keeps its
13-tick rhythm forever. The stationary decoder is unchanged. It needs
neither K nor T. All times in the table use the normal moving queue
clock, without extra waits or retries.

## What equalizes the timing?

The initial seek interleaves two [controller projections](../../../Rule30/CopperFortePair.lean).
The swapped register record moves the high in *both* shadow fields.
One order places its high at address 45, the other at 48. In each lane
the prefix through address 48 therefore contains the same number of
highs. Address 49 is low on both, yielding the next phase-four high.

Let R be the length of the binary word entering this generation, i the
number of complete records through that pair of shadows, and N their
prefix population counting all earlier records as well. For the
[actual appendants](../../../Rule30/CopperForteGeneration.lean) and payload P,

```text
L = 8(R − i) + 12i + 8 |P| N.
```

Every quantity is determined by the compiled input width. Neither
branch needs simulation during installation. The prepared date uses
one reference-trace residue shared by the two inputs.

For (0, 1) and (1, 0), the census gives N = 852,000. The phase-four
write begins at command 36,591,646,560,812 with exactly
87,824,831,794,914,464 bits in each queue.

## Why the entire return fits

Put U = 2^(K+7+L). Measure time in base periods of the binary queue.
The [interval proof](../../../Rule30/CopperForteInterval.lean) bounds the launch
of K+7 before 8U and the launch of K+8 at or after 8191U. The period of
the selected rank is 2^(K+2). Move the [calibration](../verse/README.md)
to the same residue in [16U, 17U). This preserves the contact bit.
Even the round trip to site zero and the following missed beat, which
take 259T+332 physical ticks from initialization, fit before K+8.

[The final result](../../../Rule30/CopperForteResult.lean), `simultaneous`, covers
the ordinary runs. `reports` and `recurrence` show equivalence to Mirror
halting and the recurring forty-command triples. The [diagnostic tests](../../../Rule30/CopperForteRoute.lean)
separately reverse the launch bit or receiver input.

This receives one prepared decision in the first seek sweep of one
interpreted program. It does not receive the final triples themselves,
and a station for arbitrary programs with an unknown halt time remains open.

```sh
lake build Rule30.CopperForteResult
python3 -m unittest discover -s tests -p test_copper_forte.py -v
```

[Independent numerical checks](../../../tests/python/copper/test_copper_forte.py) count the
exact packed prefix on standard Script inputs. Small Latch replays test
literal command lengths and timing. Short Rule 30 traces check residue
translation. Full Script spacetime diagrams are beyond direct replay.
