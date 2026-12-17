# Strike at a first marked launch

The [Posting](../posting/README.md) alarm samples an earlier
write. Its [causal boundary](../barrier/README.md) excludes the
later mark. Strike moves the one scheduled contact to the **actual
first marked head** on every input where the selector is decisive.
A single change at that head now suppresses the physical alarm.

Import `Rule30.ForwardLoomStrikeApproach`. Results are in
`Rule30.SparseTag.Strike`.

## Domain

The input family and target are the ones in
[Offset](../offset/README.md). For arbitrary independent
nonnegative d, m, n and one bit b, the raw tape is the sparse
fourteen-bit frame encoding of

    raise(d) (D D X H^m D H^n U E)

where X is U if b is one and D otherwise, H is U U D D, and
`raise(d)` inserts 2^d−1 U tokens before each token. The physical
detector for the fixed 65-bit word at sites −64 through 0 is tested
every ordinary tick. It eventually fires iff

    m + b ≠ n + 1.

`detects` proves equivalence with the cyclic tag target.
`initialized` gives positive-duration simulation and `nonregular`
excludes a regular language even when the spacing is fixed at d = 0.

Only m = n or m = n+1 are sensitive to b. On these inputs
`firstMark`, `trigger` and `veto` give the following chain.

* At the physical sample the pin is one iff the complete moving
  Queue reader sees a mark. A high pin is the Queue head data tap
  on the first marked command. Its entire launch and every preceding
  cyclic command are represented on this very orbit.
* The same value reappears at site 612. A one gives exactly one
  report, 612 ticks later. Zero gives silence forever.
* In the positive case, change just that marked-head cell. Every
  immediate high-head parse at every address fails and ordinary
  continuation stays silent forever. In the negative case, no
  nonempty tape parses at sample time, and a single pin flip
  produces an alarm. One neighboring change a tick before the
  sample also reverses the outcome.

For all other splits both pin values lead to an alarm through the
independent physical comparison. Those samples have no complete
nonempty parse. The marked-head trigger claim concerns the sensitive
inputs, which include every negative input.

## A single length schedule

Write l = m+n. The length N = 28·2^d·(2l+3) determines d and l.
Write l = 2a+β with β a bit. The reference is m = a+β, n = a,
b = β. This is the unique sensitive positive at that length.

At command J = 2N − 14(4l+6) the unspaced line has arrived.
One pass sends either phase of H to U D D. The next line is

    D^(3−β) (U D D)^(a+β) D (U D D)^a E.

The prefix before E has even length. The next pass puts that E
at phase zero. Its three initial zeros leave the first marked
head at command

    i = J + 98a + 42β + 73.

For the remaining tape, let A(a,h) be a concatenation of a
alternating groups, each U D D for h = 1 and D D for h = 0,
flipping h after each group. The tape v at this command consists
of four bits 1000 followed by the seven-bit token encodings of

    D^(3+β) A(a,1) D A(a,a mod 2).

The strobe age equals `launch(3i,v) − launch(0,reference)`.
The sample time t is 2^28 times this age. The live physical address
is `c.tap (3i+1) + t`. The calibration compares a pair of counts
separated by the fixed raw X gap. Time, address, phase and polarity
all use N alone. The earlier eastern boundary pairs used in inverse
installation may depend on the actual tape.

`isolation` excludes *every* nonempty parse on a nonreference
input. At the first different fourteen-bit frame the two distinct
high positions differ by at least three raw cells. Thus the first
binary discrepancy in launch rank is isolated through at least
six digits. The displaced count divided by its largest power of
two is 1 or 63 modulo 64, incompatible with any nonempty Queue
launch at any address.

## Receiver geometry

Use the same raw interior slot instructions as Offset and prepend
one turn if β = 0. Write W = 4l+2, R = `Duel.budget N`,

    r = 2R + 4W + 4
    g = W + (1−β)
    k = R + 2W.

The pin is at 1165 + 24732r + 288g. Define

    T = 1085 + 80163r + 954g + 4203k.

On both sensitive splits a physical input s gives score k+4s.
The copy at 612 occurs at tick t+T+612. The unique possible report
is at t+T+1224. See `geometry`, `common`, `rise` and `fall`.

The receiver runs autonomously from the encoded initial row. No
moving reader or mark query arms it. The length-dependent clock,
guard and inverse stripe are enormous. One scheduled contact and
the known decidable source leave universality open.

`python -m research forward_loom_strike 168` gives command 325 and tap
address 976. The tests compare direct cyclic tag trajectories,
nonreference residues and the compact pulse scripts on 216 tapes.
The full physical detector claims are proved in Lean.
