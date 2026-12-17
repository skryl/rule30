# Two regenerated heads at one stationary decision

Both branches are now **executing the same late generated command** when
the deciding bit reaches its receiver. The clock rate and installation
geometry are identical. In [Chant](../chant/README.md) and
[Cadence](../cadence/README.md) the control was still executing its first
command.

For every eight-phase Latch payload, use source inputs `1010` and `10`.
The former reaches the singleton cycle after 16 commands. The latter
enters a 48-command cycle after two commands. Both run forever.
The first has triple starts every 40 commands from 16 on. On the second,
no pair of highs is ten commands apart. Both bypass the variable
phase-five payload.

Choose any n ≥ 0, put K = 26 + 240(n+1), and write L = 2^K.
Both sources are in phase two at command K. Their tapes at K are
regenerated through actual earlier source writes. Here are their
clock-unit times, before multiplying by the same Rule 30 period R.

| Initial tape | At K | Start of K | Start of K+1 |
|---|---|---:|---:|
| 1010 | 1000000000 | 2053L − 45 | 526342L − 45 |
| 10 | 000000100000 | 8323L − 13 | 8326L − 13 |

The [calibration](../../../Rule30/CopperUnisonSetup.lean) picks D in the common
interval from 8323L − 13 through 8325L − 45. At tick T = RD the very
same moving rank K+1 that carried the generated head at its launch again
shows its value on both branches. This is a later sample. There is no
claim that the intervening cell values remain unchanged.

## How the common contact is found

The initial ages are 45 and 13. On a single reference clock let f(t)
be the rank K+1 tap at age 13+t, including the common calibration bias.
The other branch reads f(t+32). At the start of command K on the
second branch, f is zero. At 2L clock units later it is one by the
dyadic tap law. Since 2L = 32 times 2^(K−4), [bisection](../../../Rule30/CopperUnisonRise.lean)
finds a pair of samples 32 apart reading zero then one. This needs
K−4 midpoint tests of a potentially enormous reference clock.
Monotonicity is unnecessary. The tests use the payload and n only.

The finite patch between fixed periodic tails installs a high-trigger
plate with that appointment. On the active run at least 6(n+1)
complete triples have already passed unreported. A local inversion
starts transmission. The first spatial `01` at sites 0 and 1 arrives
at 259T+331, strictly during command K+10, the third high. On the other
run the same sites never show `01`. The entire receiver side through
column 41 agrees between the two unedited runs through T+1.

[Two separate diagnostics](../../../Rule30/CopperUnisonVeto.lean) locate the
causal dependence. Flip just the launch cell and the later contact bit
reverses. The same flip excludes every original-head parse at launch.
It could disturb the plate too. Flip only the later contact cell on
an otherwise intact row and the [stationary verdict reverses](../../../Rule30/CopperUnisonReceiver.lean),
including permanent silence on the edited active branch. Neither
intervention occurs in the runs used for the theorem.

[The combined result](../../../Rule30/CopperUnisonResult.lean) proves an exact
stationary test of triple existence and eventual 40-step recurrence on
these two inputs. The installation selects one opportunity in advance
and the plate reads only one of the three highs. Recognizing an unknown
terminal cycle on an arbitrary interpreter run remains open.

## Checks

```sh
lake build Rule30.CopperUnisonResult
python3 -m unittest discover -s tests -p test_copper_unison.py
```

The tests replay the source independently, apply bisection to smaller
literal moving Rule 30 taps and run a finite high-trigger plate. They
do not simulate the enormous installed boards. All-time control silence,
the common calibration, exact source timing and the moving invariant
are Lean results.
