# The selected write stays live through an unbounded queue

Import `Rule30.ForwardLoomPostingFlight` and use
`Rule30.SparseTag.Posting`. This is a second physical placement
for [Offset](FORWARD_LOOM_OFFSET.md). It samples the selected U
at the first launch immediately after its production. A single
change at that time both exchanges the physical alarm and follows
the data through all remaining writes until its head command.
The fixed alarm observes no parser output.

## Command positions

Use the Offset inputs with at least one spaced pass. In this
namespace d counts extra passes, so the expansion factor is
Q = 2^(d+1). Write H = U U D D, x = H^m D H^n U,
W = 4(m+n)+2 and N = 14Q(W+4). The last spaced pass begins at

    J = 2N − 28(W+4).

Its first three pairs are U D, U D, U X, where X = U for b = 1
and X = D for b = 0. The generated U is appended at command
J+35 on the high branch. Its first complete post-write launch
is at i = J+36. The bit becomes the unmarked phase-zero head at

    j = J + 14(W+4) + 14 = i + 56(m+n) + 62.

Use the same length-only reference as Offset, with the two run
lengths the ceiling and floor of half the block count. Let x₀
be the reference interior, w₀ the reference raw input, and v
the six zero bits followed by the token stream of
raise(1)(x₀ E) followed by D D U. The strobe count is

    z = launch(3i, v) − launch(0, w₀).

The station keeps the upper Queue down through tap 3j+1.
The clock phase is calibrated at the above *posting* launch
using the raw entry gap of Select. The two possible readings
are separated at the future head tap. The interior script still
uses only the literal individual sites in Offset. Sampling time
t = 2^28 z, reference phase and placement geometry use only N.
The lower inverse can use earlier boundary pairs.

## An ordinary physical path

On m = n or m = n+1 with X = U, `appended` proves the real
phase-seven high head, the positive-duration raw move, the
first phase-eight tape containing its newly appended U, and
the high value at the physical site. `parse` excludes complete
command parses at t for every other case. `sampleTime` locates
t inside the last spaced pass for all inputs. Every mark comes
later, by `timely`.

`single` flips just the contact cell at that launch. On the
same modified orbit the rightmost difference follows the moving
tap for every subsequent strobe by `persists`. At every command
k from i to j inclusive, the original tape has the high bit in
slot j−k. At the original command time the modified row fails
every candidate parse with a high bit in that slot, even at
other proposed addresses. This is `retained` with the general
`Fast.Clock.tailErased` lemma. In particular `noHigh` excludes
all high heads when j is reached.

For the r-th letter a of x E there is an actual production at

    J + 49 + 14r + offset(a),

where offset(U,D,E) is respectively 0, 1, 3. Each of these
W+1 intervening writes has a unique positive raw move on the
original orbit and loses its original full tape parse on the
modified one. `produce`, `through` and `spanCount` verify these
claims. They compare the modified row against the original raw
reference. They impose no alternate simulated tape on that row.

## Physical report

The marker at sites −64 through 0 eventually appears exactly
when m+b ≠ n+1. The edit gives the verdict for 1−b, by
`swapped`. Thus the same posting edit erases the alarm when
m = n+1 and creates the alarm when m = n on the high branch.
The scoring displacement and threshold are as in Offset.
There are zero or two preliminary polarity turns, so use
g = W + 2[¬sense] in its timing and site formulas. On both
sensitive splits `rise` and `fall` specify the unique allowed
alarm time. `exchangeTime` also verifies the later flip at
site 612. The unmodified orbit supports `initialized`.

`forward_loom_posting.py` computes the contact from length.
Tests replay source launches and production slots at the first
two depths. The physical claims are proved in Lean. This is a
decidable source and a single scheduled write. The subsequent
launches witness persistence of its data, without establishing
a recurring autonomous receiver for arbitrary new writes.
