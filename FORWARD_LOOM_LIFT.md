# Arbitrarily many full passes before the multiple-record contact

`Rule30.ForwardLoomLiftLanguage` imports the verification. Use
`Rule30.SparseTag.Lift`. This combines the simultaneous
[Books](FORWARD_LOOM_BOOKS.md) comparison with a genuine delay
in the sparse cyclic tag queue. One compiled encoding handles
every depth d and every list of interior U, D and E frames.

## A transparent generated pass

In a generated tape starting at phase zero, each two-token group

    U a

first discards U and then copies a. The copied token can be
U, D or E. No mark occurs and the phase returns to zero.
Applying this substitution to every letter d times replaces each
a by Q−1 copies of U followed by a, with Q = 2^d. Call this operation
raise(d). It works on every finite line. `shrinks`, `contact` and
`transparent` prove one pass, an arbitrary number of passes and
preservation of mark reachability.

Take the literal fourteen-bit frames for

    raise(d) ((E if b else D) x E).

Let n = |x| and N = 14 Q (n+2). There are exactly d full generated
passes after the initial input sweep and before the unspaced line
is reached. At command j = 2N − 14·2^r (n+2), for every r from d
down to zero, the raw Queue presents the whole generated tape
of spacing 2^r. This statement holds for b = 0 and b = 1 alike,
on their respective ordinary orbits. `physical` gives the exact
moving parse at each j and proves all these times precede the
terminal contact. The complete later source history is the one
from Books translated in command time, by `recover`.

## The contact

The first possible marked command is

    i = 2N − 14(n+2) + 3.

For b = 1 it is marked, and its tape is 1000 followed by the
generated tokens of x E. For b = 0 the common sample lies strictly
between the launches at i−2 and i−1, inside the reading of a
generated D at phase 1. `parse` rules out every complete parse
at the sample on this branch. `late` collects the positive launch,
absence of earlier marks, alarm and one-site diagnostic.

The encoder obtains Q by counting only the leading U frames and
adding one. Decimation recovers x. The placement computes the
strobe by two weighted sums using the tables A, B in
[Record](FORWARD_LOOM_RECORD.md). With y = raise(d) (E x E)
and v = x E, the strobe count is

    z = 2^(3i) (2343 + Σ B(v_j) 2^(12 + 21j))
        − (1 + Σ A(y_j) 2^(42j)).

The phase separates entries spaced by 2147483632 · 2^(42(Q−1)).
Both alternatives use exactly the same phase and z. The shift
to the real tap at 3i+1 is applied for t = 2^28 z ordinary ticks.
The placement supplies this time from the literal syntax. The
current value at the tap comes from actual Rule 30 evolution.
No online parser sets the alarm. Earlier boundary pairs may enter
the lower inverse.

## The physical comparison

Use the positional register in Books on the unspaced interior x.
The leading D/E choice enters through the actual moving cell.
`history` gives its effect through every prefix of the interior.
With B = `Duel.budget N`, the full test count is
2B + 8(2^n−1) + 1. There are n turns and a possible polarity
correction. The threshold is B + 4(2^n−1). `geometry` gives the
same stationary detector layout as in Record. When every
record in D x is balanced, the outcome depends on the sampled
bit and the unique possible alarm time is t+T+1224.
`intervention`, `returnTime`, `edge` and `exchangeTime` verify
the two separate one-cell tests.

For each fixed d, no regular language can agree with the detector
on all these inputs. This is `nonregular`. `initialized` supplies
a positive-duration simulation. `observer` compares with the
external raw reader. The source is decidable. All lengths and
depths are finite, with a single selected contact per installation.

`forward_loom_lift.py` decodes the spacing and evaluates the sums.
Its tests compare the predicted launches with raw cyclic tag
trajectories. They check every interior of length at most three
at depths zero through three. Lean proves the ordinary Rule 30
claims without replaying the enormous compiled orbits.
