# A generated Bobbin OR reaches the same two alarm cells

Supply two independent bit strings x and y. The unchanged five-rule
[Bobbin](../../forward_loom_bobbin/fifo/README.md) queue computes the OR of x, writes
from that result, and repeats the decision on its fourth sweep. The
stationary 01 at sites 0 and 1 occurs iff the **actual queue empties**,
which is exactly when x has no set bit. The second string changes the
execution and the exhaustion command while leaving the answer alone.

Fix the lengths m and n of the two strings. All 2^(m+n) runs share
one layout, one contact and one detector. They have **2^(m+n) distinct
launch dates** for the same generated decision command. There are
n+1 different first-empty command counts on the draining arm. A single
width-dependent opportunity still limits this result. It does not solve
halting for unrestricted Bobbin programs or prove universality.

## Independent records

Write X = 01000, Y = 00100. One input bit chooses between two fixed
groups of records at each of its positions. Form an early list by
repeating each x bit n+1 times. The later list contains the bitwise
complement of the early list, then y, then 5(n+1) ones.

| Group | 0 | 1 | High positions produced by a 1 after sweep two |
| --- | --- | --- | --- |
| Early | X⁵ | Y⁵ | Five 2s |
| Later | X¹⁰ | X Y⁵ X⁴ | Five 3s |

The remaining X padding comes from the [modular gate](../screen/README.md).
In order, use a groups of X⁵, the early groups, r+1 groups of X⁵,
the later groups, h−a groups of X⁵, three X records and a final
binary zero. Here a, r, h depend only on m and n. The loader never
computes either string's weight, the OR, the actual launch date or
the exhaustion command.

## Three sweeps produce the decision

Let A and B count set bits in the early and later lists. Write N for
the total number of X/Y records. Put C = A+B and let M be its maximum.

```text
C = (n+1)m + count₁(y) + 5(n+1)
M = (n+1)m + n + 5(n+1)
V = 11N + 1 + 20C
R = 11N + 1 + 20M + 1
```

The second sweep leaves write phase 4 and the list of high positions
2^(5A) 3^(5B), where powers denote repetitions. At command V the third
sweep has created exactly `X^(5A) 0^(5B)`. When A is zero this tape
empties for the first time at `11N + 1 + 25C`. For positive A the new
list contains 5A copies of residue zero and the write phase is still 4.
This nonempty queue survives forever.

At V+1 the head is the OR of x. Every five commands the same bit
returns. The common command R lies 20 times the number of zeros in y
after V+1. At **R, R+5, …, R+5(n+4)** the head is still that OR on
every input. Phase zero appends P = 10000 on high and skips on low.
All n+5 of these read/write pairs have a full moving parse before the
station contact.

## Physical signal and its limits

The stationary gate compares the lower field of the raw initial age.
An early Y increases that field. All late increments lie above it.
The [two progressions](../screen/README.md) let one strobe align
all launch histories. At the actual launch of R the raw moving cell
equals the generated head literally. At contact the same moving ray
again carries that same value. Both low and high launches precede
contact. The rail uses a generous capacity bound at R. On draining
inputs even the last emptying command has already finished at contact.

Flipping one cell **at launch** excludes every moving parse with the
old head, at every address, and flips the contact cell. A separate
one-cell flip **at contact** vetoes a report forever or ignites it
on a live run. The proofs do not assert that the first edit alone
preserves the receiver setup. Both edits are diagnostic. Neither is
part of the autonomous Rule 30 run.

The entire half-line through site zero has the same history across
all inputs through the common comparison date. The detector watches
all ticks. Single-site heartbeat loss is equivalent to the 01 event.
The gate exploits structure of this restricted input language. It
still needs a known read rank and a reserved contact.

## Verification

In namespace `Rule30.Copper.GuardField`, see `writes`, `copiesRead`,
`distinct`, `varying`, `rejected`, `toggled`, `broken`, `histories`
and `result`. The simulation relation includes the translated
physical rows and exact whole-tape parses through the first empty
tape or for every later command.

```sh
lake build Rule30.CopperGuardFieldResult
python3 -m unittest discover -s tests -p 'test_copper_guard_field.py'
```

Python replays all 49 pairs of source words of lengths zero through
two and checks phase arithmetic on a synthetic square wave. The
physical and infinite claims are Lean theorems.
