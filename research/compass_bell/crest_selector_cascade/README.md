# A generated bit redirects a later operand

The [two lookups](../crest_selector_next/README.md) can feed
an arbitrary finite list of fresh two-entry tests. One ordinary
Rule 30 tick separates each new result from the preceding result.
The installer places two cells per test. It uses no orbit values.

## One changed initial site

    python -m research compass_bell_crest_selector_cascade 000 0 1 1 0 10000111010100
    python -m research compass_bell_crest_selector_cascade 000 0 1 1 0 01000111010100

Both initial patches have 1,827 cells and differ only at site −21.
The first two program bits have changed from 10 to 01. The second
pair is 00 in both.

| Quantity | First run | Second run |
|---|---|---|
| Bit before any new test, tick 1417 | 1 | 1 |
| Generated bit after the first test, tick 1418 | 0 | 1 |
| Effective entry of the second pair | first | second |
| All eight bits from tick 1417 | 10011010 | 11110001 |
| All seven entry indices | 1001111 | 1111011 |

For instance, only the first run changes its result at tick 1419
when the first bit of the second pair changes. Changing the second
bit has the complementary effect. All these comparisons use separate
initial rows, with no intervention during evolution.

## Layout and limit

Write D = 112 + 435|w| + 17(count of ones in w). At tick D+i the
current result is at physical site D−19−i. Read the next answer one
tick later and one site farther west. This works for every finite
program length. The starting result is the second lookup of the
preceding receiver. The observation date still depends on the count.
This construction gives neither a fixed local alarm nor an autonomous
cyclic tag interpreter.

Write j = −19−2i and t = D+i. In moving coordinates H(x,t,j) is
ordinary site j+t. A command (e,f) is stored at j−2 and j−1 on row
zero as 1−f and (1−f) XOR e. Let R be H(x,t,j). Let L and C be the
two lower neighbors H(x,t,j−2) and H(x,t,j−1). The next result is
L XOR C for R = 0, and 1−L for R = 1.

There is an exact link between this physical update and the two
initial fields. Let P be the parity of zero samples on ray j before
tick t. Then

    active index = R XOR P
    next result = bias XOR (e,f)[active index]

The bias is the answer for command 00 after the same earlier
commands. Both the bias and P are independent of this command and
all later commands. They can depend on the entire prior execution.
Consequently the program has no prescribed polarity for an arbitrary
answer. It does have two independent choices at every test. Exactly
one original field controls the result.

Complement both entries in the preceding command. Just one initial
site j changes. This flips R without affecting any earlier result.
At every even t the active index changes too. At odd t the change
to P cancels the change to R and the same entry stays active.

## Verification

The six CompassBellCrestSelectorCascade modules prove the response
from the one-sided Rule 30 update. A change of the high field
persists on its own ray. On the low ray it contributes exactly once
for every earlier zero on ray j. The ordinary encoded run theorem
and its single-field and single-site consequences are in
CompassBellCrestSelectorCascadeRun.

Replay checks the physical sites with the orbit tool and recomputes
the history parities independently with packed integer updates.
It perturbs each field and each preceding command in turn.
