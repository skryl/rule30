# Median

The same cyclic tag command is actually reached on every input
in this family. Its head bit is a nonregular function of two
independent input fields. It is generated after arbitrarily many
complete passes. There is no input flag for the answer.

The installed Rule 30 row contains a physical Queue representation
of this run and an alarm on a stationary period-101 background.
For fields u and v of length n = floor(3^d/2), the following are
equivalent.

* The tag machine reaches slot 22 on a one.
* The raw Queue has a marked report at command J.
* Site zero breaks its period of 101 ticks.
* The word `00100` occurs at sites 0 through 4.
* The two fields have the same number of ones.

A one-pass deterministic reader of the literal raw tag tape needs
at least sqrt(n+1) states, even if the reader may change with n.
All inputs at the same length share a tap ray, patch length,
receiver site and report dates. Their actual command dates are
pairwise distinct, including on negatives.

## How the generated bit arises

Use the four tokens of [Sieve](FORWARD_LOOM_SIEVE.md). U has
length 8 and one at position 0, C length 12 and one at 1, E and
G length 24 with one at 2 or 3 respectively. All positions and
command indices start at zero. On a one, append the indicated
token.

| Slot | Appendant |
| --- | --- |
| 8, 12 | U |
| 1, 9, 17 | C |
| 2 | E |
| 3, 7, 10, 11, 15, 18, 19, 23 | G |
| all others | empty |

Let N = 3^d. Write F(u,v) for u, complemented v, and N−n ones,
each bit in position 8 of its own zero-filled 24-bit frame.
The raw input has F(u,v), then 2^d copies of a 24-bit frame
with its one at position 1, then E, then F(v,u).
Its length is L = 24(2(N+n)+2^d+1).

The first sweep emits

    U^m C^(2^d) E U^(2N−m),   m = N + count(u) − count(v).

Each subsequent sweep, while its depth r is positive, copies
the middle U of each triple and one C of each pair. The two
U arms together have exactly 2·3^r tokens. The middle region
is a multiple of 24 bits, so the trailing U arm completes the
same grouping. The left arm changes from m to floor((m+1)/3).
E remains E only when the left arm is divisible by three.
Otherwise it becomes G. G always remains G on these passes.

At each remaining depth r the left arm lies strictly between
3^r/2 and 3·3^r/2. Rounding therefore leaves exactly one U on
each side at depth zero. The queue is U C E U precisely on a
tie and U C G U otherwise. At command

    J = L + Σ(16·3^r + 12·2^r + 24) + 22,   1 ≤ r ≤ d,

both runs have reached slot 22. The entire queue is either
`10` or `01`, followed by the same 20 zeros, U and C. The
first bit b is the generated result. No earlier command was
marked. Every rejection stays nonempty and continues to issue
nonempty appends arbitrarily late.

For the state bound, split each tape into an outer prefix
depending on u, a middle depending on v and a suffix depending
on u. Use n+1 tie examples, one for each possible population.
If two have the same reader states at both cuts, inserting the
second middle in the first tape preserves the reader's answer
and changes the true result. The n+1 pairs must be distinct.

## Which cells actually control the alarm

Let e be the raw Queue launch, P its header period and R₁, R₀
the launch ranks at address 3J for the two possible terminal
queues. The same tap ray carries a high at t₁ = P(R₁−e) and a
low at t₀ = P(R₀−e). Their difference is
t₀−t₁ = 7P·2^(3J+1). Both full raw parses are present on every
instance. Exactly the parse for b is reached by the tag run at J.

The receiver takes the **earlier high**. On positives this is
the actual generated head. Flipping that cell at that tick
erases the moving mark, flips the later transfer cell and
prevents the stationary alarm forever. On negatives the earlier
high is a spurious marked parse outside every command of the
run. The physical comparison of literal copies rejects it.
The genuine low occurs later. This receiver does not use that
later low to control rejection.

The [Toll](FORWARD_LOOM_TOLL.md) routes have a length-only
reserve that puts their common transfer tick H after **both**
epochs. The [Anchor](FORWARD_LOOM_ANCHOR.md) constructor uses
two fixed inverse horizons per length, the common Queue origin
and ordinary forward advances selected by individual literals.
It does not calculate which epoch the tag system will reach.
The first inverse targets the high branch at the length-specific
reference rank R₁. The second uses the incoming history through H.
The target ordinal and both possible terminal words are known
from the length. This remains a prepared comparison.

At tick `commit d` the single cell `receiver d` carries the
complement of b, after both command dates. Flipping it alone
reverses both stationary reports on **every** input. All edits
refer to separate diagnostic runs. No edit, reader or counter
is required to operate the installed alarm.

For A = `date d`, the first marker tick on positives is
`Elm.date A−40`, and the first period failure is dated by
the newer sample at `Elm.date A−18`. On negatives the five
station sites stay on stock forever.

## Verification

Import `Rule30.ForwardLoomMedianResult` and open
`Rule30.ForwardLoom.Median`. See `works`, `passes`, `command`,
`genuine`, `rejected`, `distinct`, `receive`, `invert`,
`bound`, `hard`, `simulation` and `initialized`. The proof
works for arbitrary d. The finite encodings and dates are
extremely large. No numerical replay of the complete Rule 30
cones is implied. The result is specific to this fixed table
and input family. Universality remains open.
