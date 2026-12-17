# What a stationary finite-state detector must remember

On the unshifted [Fixed and Twin Queue installations](../overview/README.md),
**the 172 bits at site zero from tick 412 through 583 settle the
eventual answer of every deterministic reader with at most five
waiting states**. These bits are the same on every input. Hence no
such reader can distinguish a halting CM2 instance from a divergent
one. This includes a reader started in any common state at tick 412.

[Five.noFixed and Five.noTwin](../../../Rule30/TrackQuorumDFAFive.lean) are
kernel-checked. A separate Python replay excludes six waiting states
on a longer block through tick 11,384. Larger readers remain open.

The model samples one raw bit per tick. A fixed deterministic transition
uses the current state and the bit. The first visit to a reporting state
counts as a signal, even if the reader later leaves that state. Any
finite clock must be included in the state. A reader with the full tick
number available for free has extra information.

A **waiting state** is silent and can still reach a report on some
finite continuation. We allow arbitrarily many reporting states and
arbitrarily many permanently silent states. A trajectory that leaves
the waiting region has settled its eventual answer. For comparison,
the [one-column Bank receiver](../bank/README.md) keeps growing
registers, and the [two-sample construction](../duet/README.md)
moves its observation site.

## One obstruction for all state counts

[Danger](../../../Rule30/TrackQuorumDFABound.lean) constructs a single word
of length at most n(n+1)/2 that forces every trajectory out of its
waiting region, for n waiting states. If k distinct states currently
survive, choose a shortest escape from *any* of them. All intermediate
states are distinct, live and outside the k starts, or there would
be a shorter escape. This costs at most n+1−k symbols. At least one
state is lost. Continue after merging coincident destinations.

Thus a common prefix containing every 10-bit word suffices to exclude
four waiting states. [DFA.constantDecision](../../../Rule30/TrackQuorumDFAResult.lean)
uses the earlier verified temporal survey.

[Limit](../../../Rule30/TrackQuorumDFALimit.lean) gives more than a finite test.
For entry-zero CM2 instances on Fixed, one mathematical limiting row
agrees with arbitrarily large halting and diverging inputs on every
finite observation prefix. This holds for *any* predetermined sequence
of sites and dates. The proof uses the previously measured
[exponential common region](../../../Rule30/TrackQuorumCM.lean).

Every correct finite receiver must remain in its waiting states forever
on that limiting stream. A single word of length ≤ n(n+1)/2 therefore
never occurs on the limit, simultaneously for all schedules on which
the receiver is correct. For a stationary receiver at zero that missing
word must have length at least 11. The limit itself need not be a legal
finite input. Whether its column omits any word is unknown.

## Verifying the five-state block

One can exclude five states without searching for all 32,768 words
of length fifteen. Instead, follow the actual measured block through
all possible waiting graphs in parallel.

1. [Number](../../../Rule30/TrackQuorumDFARank.lean) the waiting states in
   order of removing a state with a transition outside the remaining
   set. There is always one because every waiting state can still
   report. Choose that descending transition at each state. All
   other edges are free. Add unused labels to reach five.
2. Label states 1 through 5 and collapse exits to 0. The chosen
   destinations form a rooted tree with each parent strictly smaller.
   There are 120 such labeled trees. [Shapes](../../../Rule30/TrackQuorumDFAShapes.lean)
   checks a relabeling of every tree to one of 20 representatives.
3. Each state now has ten choices, two for the descending symbol
   and five for the free destination. A second exit can be replaced
   by a free waiting destination, which only adds possible waiting
   paths. [Code](../../../Rule30/TrackQuorumDFACode.lean) constructs an assignment
   for an arbitrary reader and preserves every live transition.
4. [Pack](../../../Rule30/TrackQuorumDFAPack.lean) uses five integers of 100,000
   bits each. Bit u of integer i tracks whether assignment u can stay
   live from state i through the suffix already examined. Work backwards
   from the last sample, keeping a bit exactly when an allowed successor
   can survive. [Edge](../../../Rule30/TrackQuorumDFAEdge.lean) proves the required
   inclusion. [Cases](../../../Rule30/TrackQuorumDFACases.lean) checks that every
   mask is empty for a suffix of at most 172 samples.
5. [Five](../../../Rule30/TrackQuorumDFAFive.lean) checks the block against the
   physical Rule 30 column and transfers the result to the compilers.

## Independent replay

```sh
python -m research track_quorum_dfa
python -m research track_quorum_dfa --all-labels
python -m research track_quorum_dfa --states 6 --start 10556 --stop 11385
python -m unittest discover -s tests -p 'test_track_quorum_dfa.py'
```

The [replay](track_quorum_dfa.py) regenerates the column. For five
states both the 20-shape run and the unquotiented 120-tree run exhaust
the masks. Dropping the first or last sample from this particular block
produces a surviving machine in each case. The [tests](../../../tests/python/track_quorum/test_track_quorum_dfa.py)
also compare every bit with direct scalar walks for small trees.

The six-state run uses 48 tree shapes and 2,985,984 assignments per
shape. Every waiting path exits on ticks 10,556 through 11,384.
This larger calculation is an independent exhaustive experiment.
The five-state result has the full Lean proof.

## An obstruction with no bound on the number of states

A correct finite-state reader at **any single fixed site** must admit
a full binary code in its waiting language. For some waiting prefix u
and some k between 1 and 2n, every binary word of length m has a
distinct encoding of length km which the machine can read after u
without leaving the waiting region. In particular the growth of the
waiting language must be exponential. A sparse collection of expected
background rhythms cannot work.

The proof in Lean ends at [a decision procedure for CM2](../../../Rule30/TrackQuorumDFADecision.lean)
under the hypothesis of a correct reader lacking this code. The last
contradiction uses the established undecidability of CM2 termination
in [Dudenhefner, FSCD 2022](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
The undecidability theorem itself is external. The reduction assumes
an ordinary effective finite reader with a Boolean reporting test,
as would be given by finite transition and output tables.

### Why prediction errors recur

Translate the same fixed site on different Queue inputs back to the
master orbit. Different words give different ages and hence different
stationary columns. By [the two-column theorem](../../track/heartbeat_slot/README.md),
at most one column can exhibit a periodic rhythm with deviations
confined to bounded neighborhoods of a sparse clock.

[Predict.errors](../../../Rule30/TrackQuorumDFAPredict.lean) extends this to
any finite-state predictor of the next sample. The prediction may use
the current state before the bit is received. If all predictions were
correct outside clock windows after warm-up, then far enough from the
windows the reader would evolve autonomously. Within n transitions a
state would repeat. A common period is n factorial. Widening the
windows by n plus that period would cover all disruptions of the raw
column. A sparse clock here is any nondecreasing sequence with
8^j ≤ D · clock(j+1) for some constant D.

On all but at most one literal Queue word, for any such clock and any
fixed tolerance, [some state sees both next bits arbitrarily late outside
those windows](../../../Rule30/TrackQuorumDFATrace.lean). Otherwise each state
could predict its eventual off-clock value.

### Returning to the same waiting state

When such a trajectory remains live, both first bits start waiting
cycles from that state. [A shortest return](../../../Rule30/TrackQuorumDFACycles.lean)
for each bit takes at most n transitions, as no intermediate state need
be visited twice. Calling the cycles A and B, the two words AB and BA
are distinct, have equal length and both return to the same state.
[Free](../../../Rule30/TrackQuorumDFAFree.lean) proves that any concatenation
stays live and that its decoding is unique. These are words of the
abstract reader language. They need not all appear physically.

Thus a reader lacking this code must eventually leave its waiting
region on every Queue word except possibly one. A finite-state machine
can also recognize an irreversible negative answer. If a report is
still possible, [a path of at most n bits reaches one](../../../Rule30/TrackQuorumDFAVerdict.lean).

### Removing the exceptional word

Run the reader on the original instance and on an equivalent padded
instance. [Pad](../../../Rule30/TrackQuorumDFAPad.lean) inserts a leading
decrement of X, increases initial X by one and shifts every old
branch target and the old entry point by one. The first instruction
branches to the relocated entry. Repeat more times than the original
Queue word length. Both compilers [use at least X letters](../../../Rule30/TrackBeaconExtent.lean)
so the second word is different, with exactly the same termination
answer.

At each t inspect both runs through tick t. A previous report yields
true. A silent history with no reporting continuation of length at
most n yields false. At least one run must eventually give a Boolean.
Every returned Boolean is correct. Both arms are finite calculations
at each t, with no useful runtime bound claimed.
