# Orchard

Two independently prepared sets of sites can control the
[Beacon](FORWARD_LOOM_BEACON.md) clock. The corresponding cyclic
tag system can take an unbounded number of complete sweeps of its
generated tape to empty. The first sweep predicts that outcome
on this family. The later sweeps are proved for the source only.
This leaves open delivery from the end of one uninterrupted Queue.

## Independent sites

Choose N positive, 0 ≤ a,b < N and d ≥ 0. Put n = 54·3^d and
R = 2N + 1 + 9n. Use the Beacon program **1, 01, 0** and its
unchanged installer for a tape of 2R triples.

* Start with R + 2N copies of 000.
* Put 100 at slot R + 2a, and 001 at slot R + 2b + 1.
* Append 1 (011011110)^n, spelling each 1 as 100 and each 0 as 001.

All slot numbers start at zero. Each physical site can depend on
at most one of a and b. The theorem `assemble` expresses the
entire initial Rule 30 row as the bitwise exclusive-or of a common
row and two independent masks with disjoint support. The method
never compares a and b during installation.

The physical jobs in both slots run even when one decides the
outcome. If a ≤ b, the generated head of the 100 job launches
the Beacon packet. The first missing high at site 0 and the first
0010 across sites −3 through 0 occur together at
`Beacon.date (R + 2a)`. Every input job and the terminator have
finished by then. With b < a the 001 job locks the channel, and
the oscillator keeps its original period of 13 forever. The later
100 job still has a high generated head in this case. The one-site
tests in Beacon apply via `positive` and `negative`.

Any deterministic protocol where one party sends a single message
from its mask to the other party with the other mask, to decide
whether the clock breaks, needs at least N possible messages.
Indeed a receiver using b = min(i,j) distinguishes i and j for
any distinct first arguments. This lower bound concerns the two
separate masks. On the interleaved tape a scan for the first
occupied slot suffices.

## Tag dynamics

One sweep consumes the whole current tape. The first sweep writes
either 101 or 011 followed by (011011110)^n. The source phase
is zero. In the former case, nine more sweeps leave phase one and
(010010101011)^(2·3^d). Every pair of sweeps divides the number
of copies by three while it is a multiple of three. Two remaining
copies take 60 commands in eight sweeps to drain. Altogether
exhaustion first occurs at sweep **18 + 2d**, after precisely
**6R + 1899·3^d + 10** commands.

In the other case, the fourth sweep reaches phase two with
01 (101)^n. The next sweep reaches phase one with 1 (011)^n.
That pair of states repeats over 3 + 6n commands. The tape
never empties.

In `Rule30.ForwardLoom.Orchard` see `assemble`, `finished`,
`messages`, `intrinsic`, `consumed`, `persistsForever`,
`divideCount`, `returns` and `tapeOrder`. Run
`lake build Rule30.ForwardLoomOrchardResult` to check the proof.
