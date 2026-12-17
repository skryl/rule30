# Which Bobbin inputs could carry a universal program?

The original table uses `10000, 00100, 01000, 0, 00110`.
[AlarmBound](../../../Rule30/BobbinAlarmBound.lean) rules out one proposed
shortcut. A total computable compiler preserving halting cannot map
every two-counter instance into the union of these two families.

* [Delayed returns](../../forward_loom_bobbin/overview/README.md) start with n copies of P
  and one X, Y or W, where n = 5d + 8.
* [Lace comparisons](../lace/README.md) encode arbitrary lists of bit pairs.

Given just the resulting binary tape of length L, run the five rules
for **floor(26 L / 5) − 4 commands**. The tape will ever empty if
and only if it has emptied by then. The test needs no family label.

## Why the deadline works

The W branch has L = 5(n + 1). Its first empty time is 26n + 22,
exactly the deadline. X and Y keep circulating. For a Lace tape of
m pairs let c = 20m + 3 and let h count the highs in the length-c
choice string. The input has length 5c + 1. Unequal strings never
empty. Equal strings empty at command 11c + 1 + 5h. Since h ≤ c
and c ≥ 3 this is before the same deadline.

The Lean theorem supplies a Boolean procedure `decideVia` and proves
it answers two-counter halting correctly given any compiler satisfying
the two promises. The external [undecidability theorem for CM2](https://doi.org/10.4230/LIPIcs.FSCD.2022.16)
then excludes a total computable compiler of this form.

This leaves the [full Bobbin input language](../../forward_loom_bobbin/fifo/README.md)
open. An extension using [computed continuations](../../forward_loom_bobbin/exact/README.md)
would need to escape every computable bound on terminating runs and
retain an intrinsic alarm across the enlarged family.
