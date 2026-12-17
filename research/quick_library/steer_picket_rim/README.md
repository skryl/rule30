# Only the exact Picket background can remain sensitive forever

Install [Picket](../steer_picket/README.md) as usual. All sites
below 2 match the background, with zero at residue 1 modulo seven
and one elsewhere. Sites from 2 onward are arbitrary. A visit is
one observation every four ticks. The first low at site 2 starts
the first `101` at site 0, visible across three ordinary ticks.

Consider an installation that stays silent forever. Can changing
initial sites arbitrarily far east still produce a report?
[Lean proves](../../../Rule30/QuickLibrarySteerPicketRimRigid.lean) that
**the entire row must be the exact background** for this to be
possible. In every other silent installation there is some finite
prefix that already forces silence for all eastern continuations.

This leaves one candidate. Whether the exact background is sensitive
at every distance remains open. The question concerns changes in
the initial row. Editing a cell during the run is a different test.

## Why the first difference matters

Compare the evolving row to the evolution of the pure background.
The westernmost discrepancy can move either way. It can never
disappear or go more than 207 cells east of its original position.
If the original discrepancy is on a pin, at residue 2 modulo seven,
the bound tightens to **five cells**. Both statements hold on all
ordinary ticks, including after an alarm.

[Vault](../steer_picket_vault/README.md) proves that on any
forever-silent installation still sensitive to distant changes,
each fixed strip must eventually agree exactly with the background
on every visit. A first discrepancy bounded from the east prevents
that agreement in a sufficiently long fixed strip. This leaves only
the full background.

## The remaining finite tests

Place a first low at the pin at site `7k+2`, everything west of it
exactly on background. Leave the eastern continuation free. Does
**some** continuation lead to a first report at site 0?

If the report occurs, every intervening pin must see a first low
in order. The time between first lows at successive stations is
between 8 and 17,955 visits. These are proved bounds, with no claim
of optimality. The upper bound comes from applying the five-cell
limit to a low at site 9. Every visit will differ from background
somewhere through site 14. Vault allows at most 17,955 visits that
differ anywhere through site 16 before a first report.

[Reach](../../../Rule30/QuickLibrarySteerPicketRimReach.lean) proves that
sensitivity at arbitrarily large distances is equivalent to a
positive answer to the following test for **every** k.

* Place the first low at site `7k+2` at tick zero.
* Choose the higher sites, using only zeros from `71820k+3`
  onward.
* Look for the first low at site 2 between visits `8k` and
  `17955k`, inclusive.

The cutoff on the right follows from the light cone. Any fixed test
is finite but can be very large. A proof for all k still needs a
construction or invariant. A single distance with no solution
would rule out this form of sensitivity. Neither outcome alone
settles Rule 30 universality.

## Checking the result

[Table](../../../Rule30/QuickLibrarySteerPicketRimTable.lean) stores short
prefix trees for each of four phases and seven site residues.
The position of the first discrepancy plus a nonnegative height
read from the appropriate tree cannot increase. The
[checker](../../../Rule30/QuickLibrarySteerPicketRimCheck.lean) locates
the first new discrepancy, then bounds its resulting height.
[Sound](../../../Rule30/QuickLibrarySteerPicketRimSound.lean) and
[Front](../../../Rule30/QuickLibrarySteerPicketRimFront.lean) lift that
calculation to arbitrary infinite rows. [Relay](../../../Rule30/QuickLibrarySteerPicketRimRelay.lean)
proves the timing bounds for consecutive stations.

```sh
python -m research quick_library_steer_picket_rim
python -m unittest discover -s tests -p test_quick_library_steer_picket_rim.py
lake build Rule30.QuickLibrarySteerPicketRimReach
```

The height is a proof device. The physical report still consists
of three ordinary bits at one fixed site.
