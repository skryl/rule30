# A single cell reaches a live late Queue command

Import `Rule30.WatchHeadCanalEdgeWrites`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge`.

The fixed cyclic program has appendants `0` and `1`. Mark phase
one. Use the tapes `(10)^k 1b` with k at least 15 and b a bit.
The two initial rows at each k differ at exactly one cell. All
earlier command times agree, including k misses at the marked
phase and k+1 nonempty appends. The next command, numbered
`2k+1`, reads b while k+1 generated zeros wait behind it.

The detector is the single word 000111 at absolute sites 0 to 5.
On a one the very first occurrence is at that command boundary T.
On a zero there is none, forever. At tick T the actual Queue tap
`6k+4` is site zero and contains the complement of b. Setting it
to zero or one in a diagnostic row enables or prevents detection
on that very tick. The test is instantaneous. No conclusion about
later detections on the edited row is required.

## Proof route

* `Writes.singleton` identifies the sole change at site −T.
  `Writes.commands` places each earlier moving Queue command
  independently of b.
* `Writes.genuine` proves the active append count, earlier
  rejections, the actual marked command, literal tap and alarm.
  `Writes.sourceAlarm` proves source equivalence.
* `Edge.inspected` works for an arbitrary original prefix of
  length at least 30 and any remaining suffix length. Earlier
  source marks are outside that single test.
* `Address.activeTap` works for any address at least 91 and
  any selected even arrival tick. Thirteen possible offsets in a
  single period-533 reference medium line up the necessary phase.
  A checked 96-tick prefix joins the blank half-line to its
  recurring negative history. The positive singleton travels on
  the rightmost differing ray. It cannot affect the six-cell
  detector before the chosen instant.

## Scope

This construction chooses one position and prepares its time T
from the original prefix and the remaining length. The timing
calculation does not read b. The repeated source commands are
genuine raw Queue moves. The moving interpretation uses a launch
age and field lengths, while the detector sees ordinary sites
at every tick. This is one selected late test. It does not find
the first marked address of an unrestricted program. The inverse
strip and tick counts grow very quickly. The results are symbolic
Lean proofs, including permanent silence of the negative input.
