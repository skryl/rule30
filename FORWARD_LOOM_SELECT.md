# An unmarked generated command controls both alarm outcomes

Import `Rule30.ForwardLoomSelectDiagnostic` and use
`Rule30.SparseTag.Select`. The contact reads an ordinary U
data command at phase zero. Erasing its high head suppresses
the alarm on one infinite family and creates the alarm on
another. Both families have arbitrarily many previous complete
generated passes. The same circuit compares all records.

## The two branches

Use the fourteen-bit frames for

    raise(d) (D D X x E)

with X = U for b = 1 or D for b = 0. The interior x is any
line of U, D and E, of length n. The [Lift](FORWARD_LOOM_LIFT.md)
substitution gives every token a block of length Q = 2^d. Put
N = 14 Q (n+4), the raw length. After the initial sweep, every
full generated tape of spacing 2^r, for r = d down to zero,
appears at command

    j = 2N − 14·2^r (n+4).

`physical` proves the raw moving parses before contact on both
branches. The first two D tokens are copied unchanged in fourteen
commands. At i = 2N − 14(n+4) + 14, phase zero, the generated
head is X and the remaining tokens are x E D D. No command
up to and including i is marked.

For X = U the physical contact sits exactly at this launch,
with its whole command tape present. For X = D the same
contact time is strictly between the launches at i−6 and i−5.
It falls inside the phase-eight reading of the second D.
`parse` rules out any full command parse on this branch.
`unmarked`, `interval` and `timely` locate these events and show
that every possible marked command is later on both branches.

The placement decodes Q from the initial U frames and obtains
x by decimation. Write A and B for the tables in
[Record](FORWARD_LOOM_RECORD.md), y = raise(d) (D D U x E)
and v = x E D D. The strobe count is

    z = 2^(3i) (1198375 + Σ B(v_j) 2^(21 + 21j))
        − (1 + Σ A(y_j) 2^(42j)).

The physical contact time is t = 2^28 z. The phase calibration
uses the fixed entry gap 4194288 · 2^(42(3Q−1)). The calibration,
z and the comparison script are common to both b. As in Lift,
the lower inverse may use earlier physical boundary pairs. The
compiler supplies the sampling time and the ordinary orbit supplies
the cell at tap 3i+1. The external moving reader is used to prove
what this cell represents.

## Accumulating a signed value

Four initial true tests give 4b hits. Continue with the positional
script of [Books](FORWARD_LOOM_BOOKS.md), starting at m = 4,
a = 1. For each earlier prefix of x, `history` locates the physical
pulse, and `measure` gives its signed timing displacement. In the
record calculation the first three tokens D D X set the opening
rank to −2b. Each E starts a new record. The terminal score equals
the threshold exactly when every record has rank zero. No sign or
rank test occurs in the instruction generator.

With reserve R = `Duel.budget N`, the complete tape has
r = 2R + 16(2^n−1) + 4 tests, g = n turns plus one possible
polarity correction and threshold k = R + 8(2^n−1). The tap
arrives at site 1165 + 24732r + 288g. The delay parameter is

    T = 1085 + 80163r + 954g + 4203k.

`detects` proves eventual appearance of the fixed 65-bit marker
at −64 through 0 iff the sparse target is reached. `initialized`
provides the positive-duration simulation. `observer` compares
with the external raw reader. At contact, `single` changes only
the tap. `swapped` identifies the resulting alarm with reachability
for the opposite X, for every d and x. `noHigh` shows the edit
on a U launch also erases every high-head parse there.

## A nonmonotone choice

For x = U^m D U^n, the alarm condition is m + 2b ≠ n+1.
On m = n+1 put a = b. On n = m+1 put a = 1−b.
At time t+T+612 site 612 is a. The fixed marker appears exactly
at t+T+1224 if a = 1 and never appears if a = 0.
`rising`, `falling`, `edge` and `returnTime` give these equalities.
Flipping just this later cell exchanges the outcomes at the
remaining delay of 612 ticks by `exchangeTime`.
`diagnostic` gives both directions of the initial U edit.

`nonregular` applies at each fixed depth. The source remains
decidable and placement selects a single finite contact.
`forward_loom_select.py` evaluates the sums and compressed
instructions. Its tests compare both branches on all interiors
of length up to three for d up to two. Lean proves the ordinary
Rule 30 claims at arbitrary finite depth.
