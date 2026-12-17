# When a finite packet suffices to decide detection

`Rule30.Two.Reach.Monitor` proves a restriction on candidate two-counter
reductions. With effective input cutoffs, a common command stream and
finite state at arbitrarily late aligned interfaces, reachability of a
signal is decidable **using a fixed finite list of negative examples**.
The examples depend on the monitor as a whole. There is no requirement
that a general algorithm infer the list from a description of a monitor.

This extends the permutation comparison in
[TwoBarringtonFiniteEdits](../../../Rule30/TwoBarringtonFiniteEdits.lean).
Transitions may merge states. Both transitions and tests may depend on
absolute time, and the common commands need never become periodic.

## Why finite advice works

`Device` has a Boolean signal and an optional key with at most d values.
Equal nonempty keys at the same time imply agreement on existence of a
signal from then onward. Every finite family of never-signaling inputs
must have some common time with all keys available. No effective bound
on such a time is needed.

1. Take pairwise never-meeting negative inputs. At a common interface
   their keys are all distinct, so there are at most d.
2. Extend until maximal. Every other negative input eventually shares
   a key with a member. This is `Device.basis`.
3. Test the new input in chronological order. A signal means yes.
   Before any signal, meeting a fixed negative example means no.
   `Device.search` implements this loop. Its existence proof is used
   for termination only. `Device.decision` proves correctness.

`Orbit.protocol` implements the usual case with a shared command tail
after each input's own cutoff. `Orbit.decision` permits unbounded states
between a cofinal set of common checkpoints when an effective optional
key determines the state at the checkpoints. All claims about effective
decision assume computable signals, keys and input representations.
The finite list in Lean is existential and can be fixed as constants
for a single proposed reduction on ordinary finite input words.

## A physical boundary for the 39-tick five-state gate

For the dense gate a known cutoff on command differences is enough.
For the separated gate a known geometric radius of differences from
any common background already suffices. `unchanged` proves that
expanding all idle commands in the separated tape into the dense clock
preserves every initial site. Direct command addresses turn exterior
agreement into alignment of all future commands.

At tick t measure relative sites from `−floor(6t/13)`. The following
are uniform guarantees, including intermediate physical ticks.

| Hypothesis | Observable within this theorem |
| --- | --- |
| Shared dense command tail with effective cutoffs | Any time-dependent test on the moving half-line through site +5 |
| Shared separated exterior with effective radii | Any time-dependent test on the moving half-line through site +8 |
| Either, only at 39-tick boundaries | Moving half-line through site +7 |

The half-line is visible by a Rule 30 prefix proof. One- and three-tick
steps certify the right edge in all 39 phases. Agreement of the entire
region farther left follows by induction on the remaining cells.
`Tape.detector` and `Separated.detector` specialize to any fixed pattern
detector in the indicated region. `Separated.two_counter` turns an
assumed recognition theorem into the Boolean decision from at most
five ordinary negative instances. A stationary detector left behind
by the moving register need not remain in the region.

## One extra command bit in the physical packet

After a low command and one further slot, eleven register cells evolve
on the following six words. The entries give successor indices.

| Index | Word | Low | High |
| --- | --- | --- | --- |
| 0 | 1102 | 3 | 0 |
| 1 | 1262 | 4 | 1 |
| 2 | 1050 | 0 | 4 |
| 3 | 562 | 1 | 3 |
| 4 | 1970 | 2 | 5 |
| 5 | 26 | 0 | 4 |

The last word projects to eight-cell state 2. At either arrival in
state 2, site `10−18k` at tick `39k` is the complement of command
`k−1`. Both versions have the same next state. The separated stream
always has a low command at slot 1, so from slot 3 on the eleven-cell
window is determined by the state and the preceding command. This
gives the wider all-tick guard with the same five-example budget.

`sharp` and `wider_sharp` show why the respective guards stop at +5
and +8 on a single slot. With code 26 the first free bit just to the
right of the word can alter the next site beyond the guard at tick 2.
This sharpness result permits arbitrary right exteriors. It does not
claim that both exteriors arise on the canonical serial initializer.

## Relation to the finite-patch construction

[TwoReachDwell](../dwell/README.md) has an existential patch width.
`Resident.all_prefixes` improves its bound on actual high commands
to `(2·unit(m)+18)·P(M)`, independent of both operands and horizon.
`Resident.bands` locates the separated variant's edits in at most
that many disjoint bands. Every occupied band has a direct positive
command cell. Their positions can be arbitrarily far out.
`Resident.separated_check` proves that supplying an exterior radius
r would decide halting from the sample at release index `floor(r/57)`.

## Verification

```sh
lake build Rule30.TwoReachMonitorSharp Rule30.TwoReachDwellBands
python3 -m unittest discover -s tests -p test_two_reach_monitor.py
```

Tests exercise negative advice on sparse interfaces, all six extended
word transitions, formation under arbitrary subsequent commands, all
39 phases with varying right exteriors, and both sharpness examples.
