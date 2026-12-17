# How quiet must a Picket receiver stay?

Suppose the [Picket receiver](../steer_picket/README.md) eventually
reports a first low at site 2. On **at most 133 earlier visits** can
any site from 0 through 9 differ from the period-seven background.
The bound holds for every initial eastern continuation and every
waiting time. One visit occurs every four ordinary Rule 30 ticks.

For example, if the first report starts on tick 400,000, at least
99,867 earlier visits must have had the entire ten-site block in
its background state. Repeated traffic through the neighboring
station during a long wait would spend this budget. Once 134
exceptional visits have passed without a report, a first report
is impossible on that orbit.

The result concerns only the particular Picket installation. There
is no bound here on how many visits match the background before a
first low. A long stretch of exact background may still end in a
real arrival.

## What the receiver sees

Install zero at sites congruent to 1 modulo 7 and one elsewhere,
up to and including site 1. The entire rest of the initial row is
arbitrary. On a visit with site 2 high the western half restores
after four ticks. A low on a visit gives the first `101` at site 0,
checked at every ordinary tick. The pulse in
[Cascade](../steer_picket_cascade/README.md) is one example.

A visit is exceptional here when the row differs from the stock
anywhere through site 9. Before a first low, this is equivalent
to differing somewhere in the ten-bit word packed as `0x2fd`
with site 0 at the low bit. Several differences in one visit
count only once.

## Longer strips and indefinite silence

[Strip](../../../Rule30/QuickLibrarySteerPicketVaultStrip.lean) proves that,
for every natural number k, fewer than `134^k` visits before a
first low can disagree anywhere through site `7k+2`. The bounds
need not be tight.

| Last site | Maximum exceptional visits proved |
|---|---:|
| 2 | 0 |
| 9 | 133 |
| 16 | 17,955 |
| 23 | 2,406,103 |

There are two possibilities if the receiver stays silent forever.

* Some finite eastern prefix already forces permanent silence for
  every continuation. The remaining sites can contain arbitrary data.
* Changes arbitrarily far east can still induce a first low, with
  every lower site unchanged at installation. In that case every
  fixed finite strip eventually agrees exactly with the background
  on **all** later visits. Each strip has its own settling date.

The second claim follows by copying a finite past from a nearby
reporting orbit and applying the same count. [LimitSet](../../../Rule30/QuickLibrarySteerPicketVaultLimitSet.lean)
proves this implication. It does not establish that such a sensitive
silent orbit exists, nor that all sites settle at one common time.
The question of unbounded physical transmission remains open.

## How the bound is checked

[Tree](../../../Rule30/QuickLibrarySteerPicketVaultTree.lean) and
[Ranks](../../../Rule30/QuickLibrarySteerPicketVaultRanks.lean) give one
finite decision tree at each phase. At a visit, rank zero means
the rank can never increase. A low has rank one. A high visit away
from the stock has either rank zero or an odd rank of at least
three. Such a positive odd rank must strictly decrease on the
next tick. The maximum starting rank is 267.

[Sound](../../../Rule30/QuickLibrarySteerPicketVaultSound.lean) verifies the
local inequalities for arbitrary rows. [Limit](../../../Rule30/QuickLibrarySteerPicketVaultLimit.lean)
then shows that E exceptional visits before a first low require
a starting rank at least `2E+1`. To extend the bound, shift by seven
sites. Every time the next station agrees with the receiver's stock
and a later report is possible, that next station must see a low
even sooner. Its own budget applies until then.

The generator searches finite prefix graphs, refining only
unresolved cycles. It can discard an eastern site when the known
high bit masks that site in the local rule. A separate verifier
checks the finished trees. The Lean elaborator expands packed
numbers into tree data, and the kernel independently checks the
data and all transition inequalities.

```sh
python -m research quick_library_steer_picket_vault
python -m unittest discover -s tests -p test_quick_library_steer_picket_vault.py
lake build Rule30.QuickLibrarySteerPicketVaultLimitSet
```

The rank is a proof tool. Computing it is unnecessary to detect
the physical three-tick signal.
