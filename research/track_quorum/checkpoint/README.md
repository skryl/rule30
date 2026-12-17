# A bounded reader must keep consulting the orbit

Consider the unshifted, unedited eight-rule [Fixed](../../../Rule30/DoubleRelayBobbinTrackFixed.lean)
or [Twin](../../../Rule30/DoubleRelayBobbinTrackTwinSource.lean) compiler.
Suppose an effective reader with finitely many states reports at
some finite step exactly on terminating CM2 inputs. It may use the
absolute step number for free, both to update its memory and to choose
the site and date of each raw observation. The usual stationary
reader takes site 0 at the current tick.

[Checkpoint.fixedRule and twinRule](../../../Rule30/TrackQuorumCheckpointCM.lean)
give the following necessary behavior.

* Choose any computable sequence of checkpoints tending to infinity
  and any lower bound on the initial X counter. There is **one fixed
  divergent input** above the bound with the following property.
* For every desired multiplicity and every cutoff, at some later
  checkpoint the state of this input is simultaneously reached by
  at least that many divergent inputs and at least that many halting
  inputs. In each group the initial X values are distinct. No member
  has reported before that checkpoint.
* On that same divergent run, arbitrarily late reads affect the
  actual response. At such a read there is an unreported halting
  partner in the same state giving the opposite raw bit at the
  very same spacetime point. The two bits cause different next
  states or a report on just one run. The partner can have arbitrarily
  large X. These decisive reads may come after the checkpoints.

The compilers receive actual CM2 inputs at entry zero. The inputs
can have different programs. The result does not require correctness
on any edited row, any arbitrary initial Queue word or any fabricated
observation history. In particular, a finite-state device cannot do a
finite survey on every divergent input and then merely consult an
external clock forever, even if the last relevant probe has no known
time bound. [forcedDecision](../../../Rule30/TrackQuorumCheckpointCM.lean)
makes that consequence explicit.

This leaves open a finite-state physical detector that continues to
make such choices. It also leaves open detectors retaining unbounded
information. The [small persistent register](../subset/README.md)
illustrates the second possibility.

## Precise scope of the reduction

The Lean theorem is a disjunction. Either there are fixed finite
parameters that make [decideAt](../../../Rule30/TrackQuorumCheckpointRace.lean)
a total decision procedure for CM2, or the collisions and late choices
above occur. The proof verifies that searching successive indices
eventually returns a Boolean, and that **every** Boolean it returns
is correct. For a computable reader, computable checkpoint clock
and effective compiler, each trial is finite. The finite parameters
may be hardcoded. The proof needs no algorithm to find them uniformly
from the proposed detector.

Ruling out the first alternative uses the external undecidability
of two-counter termination in
[Dudenhefner, FSCD 2022, Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
That theorem is not formalized here. No undecidability axiom appears
in the Lean proof. No claim is made for an oracle supplying noncomputable
times or transitions.

[Checkpoint.physical](../../../Rule30/TrackQuorumCheckpointRaw.lean) needs
only a uniform bound on the number of different memories reached by
divergent starts **at the selected checkpoints**. The set of memory
values may vary from date to date. Between those dates the computation
may use larger memory. A fixed finite machine satisfies the condition
for every clock. The general counting argument in
[alternative](../../../Rule30/TrackQuorumCheckpointRace.lean) is independent of
the cellular automaton and makes no assumptions about how the memories
were computed.

## The proof

1. **Choose representatives.** At most K distinct states can be
   occupied by divergent runs at a checkpoint. Take a largest finite
   family of fixed divergent inputs whose states are pairwise distinct
   at arbitrarily late checkpoints. Such a family has at most K members.
   At these checkpoints, any other fixed divergent run eventually
   always agrees with one of them. Otherwise it could be added to
   the family. See [roster](../../../Rule30/TrackQuorumCheckpointRoster.lean).
2. **Suppose the collisions fail.** For each representative there is
   then a multiplicity and a cutoff beyond which at least one of the two
   outcome groups in its state has fewer than that many distinct X
   values. Finitely many representatives give a common multiplicity
   m and a common cutoff.
3. **Certify the divergent side.** For a representative, look for a
   fixed divergent input that repeatedly shares that state on the
   remaining checkpoints. Restrict to these dates and raise the X floor
   beyond that input. After m successes, comparing against the selected
   finite list certifies m distinct divergent X values there. If a
   search fails, every fixed divergent input of sufficiently large X
   eventually misses the representative on the remaining dates.
   Repeat over the finite family. Some unbounded subsequence remains,
   on which every sufficiently large fixed divergent input eventually
   passes one comparison. These choices are used to prove existence.
   The decision search does not test membership in the subsequence.
   See [peers](../../../Rule30/TrackQuorumCheckpointPeers.lean) and
   [cover](../../../Rule30/TrackQuorumCheckpointCover.lean).
4. **Race against a report.** At trial i first look for a report on
   the queried input at step i. Otherwise, beyond the common cutoff,
   check more than m times the number of representatives in equivalent
   [padded copies](../../../Rule30/TrackQuorumDFAPad.lean) of this input, with
   successively larger starting X values. Return false if all copies
   are still unreported and each passes a comparison at the same
   checkpoint. A halting batch cannot do this. Every passing state
   has fewer than m unreported halting X values. A divergent batch
   eventually passes together along the unbounded subsequence because
   there are finitely many copies. See [budget, many and decision](../../../Rule30/TrackQuorumCheckpointRace.lean).
5. **Find a real branch.** Follow a divergent input and a still-silent
   halting partner from a common state until their first differing
   response. Such a step exists because the latter must report. At
   the step, equal states and equal clock values select the same
   physical observation point, so it is the opposite raw readings
   that change the response. See [responsive and needed](../../../Rule30/TrackQuorumCheckpointRaw.lean).

## Reproduction

```sh
lake build Rule30.TrackQuorumCheckpointCM
python -m research track_quorum_checkpoint
python -m unittest discover -s tests -p 'test_track_quorum_checkpoint.py'
```

The finite physical check uses the Queue table with sole rule `1`
and words of length at most three. Every high is replaced by a high,
so exactly the all-zero words halt. Immediately before tick 16, four
halting and four divergent words share the empty word's complete
site-zero history. At that tick the raw bit separates the empty input
from every diverger. The tests compare the branch against scalar
Rule 30 light cones.

The second check exhausts 1,024 assignments of two states to five
divergent and five still-unreported halting X values. With threshold
two, 72 assignments have no state containing at least two of each
outcome. None of those pass the comparison for the whole halting batch.
A negative control shows why too few copies could give a wrong answer.
The infinite statement comes from the Lean proof.
