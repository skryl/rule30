# A forbidden interval of repair speeds

[The kernel-checked theorem](../../../Rule30/MovingLinkWindow.lean) rules out
an infinite schedule of fresh 41-cell Canal links with cumulative dates

    51j − C ≤ s(j) ≤ 56j + C

for any fixed C. No individual delay has to lie in this interval.
For example, alternating 40 and 66 ticks would keep the average near
53. Such a schedule cannot continue forever. A run of exact 53-tick
[repair steps](../link_course/README.md) has at most **106 links**.
This upper bound may be loose.

The assumptions on each new station are those of
[the angled comparison](../link_angle/README.md). Phase 11 is ready at
d+41j on date s(j), the next link is still damaged, and the quiet
lower clock persists there until the following date. Dates start at
zero and obey s(j) ≡ j mod 13. Nothing is assumed about the eastern
tail. This result leaves other speeds and interrupted clocks open.

## Why the interval is wider

The earlier estimate charged every discrepancy the worst possible time
shift. Only a few phases require long searches. Moreover, the phases
encountered on a chain of discrepancies constrain one another.

Let R = 53i − 41t. [The band lemma](../../../Rule30/MovingLinkBand.lean)
shows that the next discrepancy can be taken with rank loss h between
1 and 106. This follows because the finite certificates check only
two boundary cells. If the next time is t+z, then h ≡ 41z mod 53.
So each allowed time displacement permits at most two possible losses.
The phase p at site i−1 obeys 53p ≡ R+53(a−1) mod 533.

[The cost tables](../../../Rule30/MovingLinkCost.lean) assign two integer
corrections B and F to this residue. Lean checks every possible local
transition, writing primes for the next residue.

    −533z ≤ 305h + B − B′
     533z ≤ 172h + F − F′

The corrections cancel along a chain. [The resulting bound](../../../Rule30/MovingLinkBudget.lean)
guarantees a discrepancy at least n ranks lower, as long as
533t ≥ 305n + 696491. Its time u satisfies 533u ≤ 533t + 172n + 280203.
The constants cover the initial and final corrections, the last step's
possible overshoot and the need for enough past rows.

## Applying the bounds

For exact repairs, start at the damage on date 53·71 and take n = 4253.
The witness would still occur during the first 107 links, yet its rank
puts it inside the already clean region. Thus 107 steps are impossible.

For variable delays, start at a sufficiently late date s(j) and take
n = 89j. Let s(m) be the first date after the resulting discrepancy.
Its time bound and the two outer inequalities on dates force

    s(m) − 53m ≥ s(j) − 53j + (89j − 4252)/41
    56m + C − s(m) < 56j + C − s(j).

Starting sufficiently late keeps the first difference large enough to
repeat the argument. The second inequality would then give an infinite
strict descent of nonnegative integers.

```sh
lake build Rule30.MovingLinkWindow
python3 -m research moving_link_cost > /tmp/angle-costs
grep -E '^def (backCost|aheadCost)' Rule30/MovingLinkCost.lean | diff /tmp/angle-costs -
```
