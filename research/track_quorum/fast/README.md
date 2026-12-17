# One ray per candidate and a clockless three-state detector

For the [ordinary Queue](../../compass_queue/overview/README.md) there is a predetermined
site at every physical tick. A fixed three-state machine consumes
**one raw bit per tick**. On either universal eight-phase installation
it reports after any chosen cutoff precisely when the source CM2
machine terminates. Every run is an unedited Rule 30 orbit.

The path still needs an external calculation with absolute time,
the fixed program, and finite calibration whose cost grows with the
trial. The detector receives none of these quantities. The path
can jump and its lag is unbounded. A stationary physical halt marker
remains open. See [stationary false alarms](../overview/README.md) for
restrictions on that stronger goal.

## Exact statements

* [Raw.cm2 and Raw.twinCM](../../../Rule30/TrackQuorumClockless.lean) cover
  the two universal interpreters. The input word affects the initial
  patch only. Every source table and register choice for a given
  interpreter uses the same path.
* [Raw.byDate](../../../Rule30/TrackQuorumClockless.lean) counts ordinary
  Rule 30 ticks. A report occurs strictly before
  **P · 48 · 16^(n+1)** if and only if the cyclic tag queue halts
  in at most n deletions. Here P is the strobe period determined by
  the program header. The bound is exponential in cyclic tag steps.
  Those steps can themselves greatly outnumber the original CM2
  steps. This is neither a polynomial bound in the source running
  time nor a halting deadline known from the input size.
* [Fast.polynomial](../../../Rule30/TrackQuorumFast.lean) concerns the
  numerical label of **one proposed history**. Its final strobe
  number is strictly less than 48 times the fourth power of that
  label. The number of possible histories grows exponentially with
  their length.

## The receiver

The following is the entire [detector](../../../Rule30/TrackQuorumPulse.lean).
Start idle. Each entry gives the next state. Only one transition
issues a report.

| State | Read 0 | Read 1 |
| --- | --- | --- |
| Idle | Idle | Armed |
| Armed | Pending | Armed |
| Pending | Idle and report | Idle |

The path can always read a high by following the easternmost one,
or a low at its immediate eastern neighbor. These are real Rule 30
cells. The [address function](../../../Rule30/TrackQuorumRaw.lean) uses them
to provide four-bit sequences.

| Readings | Effect starting idle or armed |
| --- | --- |
| 1011 | Arm |
| 0101 | Hold the state |
| 1101 | Clear |
| 0000 | Test and clear. Report on the second bit if armed. |

At a data appointment only the first bit depends on the input.
The three following readings are 101, so a high clears the register
and a low preserves it. Each candidate begins with an arm and ends
with a test. All padding uses 0101. The clockless machine never has
to identify which of these groups it is in. [Raw.exact](../../../Rule30/TrackQuorumRawState.lean)
rules out all intervening false reports, tick by tick, for any
prescribed clock with known markers and unknown data at strobe
indices congruent to 1 modulo 3.

## Why one moving ray suffices

The [two-photograph trial](../../../Rule30/TrackPairReadTrial.lean) checks
a proposed history h using a fixed delay depending only on h and
the program. At level j = 3·|h| the candidate requires one particular
residue of the stream phase s.

```
s = 2^j mod 2^(j+3)
```

Instead of scanning a spatial band, read the single calibrated tap
k = j+2. Its strobe trace f satisfies

```
f(s + 2^k) = 1 − f(s).
```

The power-of-two anti-period makes the fundamental period exactly
N = 2^(k+1). The first half of any cyclic rotation determines the
second half. Hence every length-N/2 temporal word distinguishes
its starting phase. [Phase.distinguish](../../../Rule30/TrackQuorumPhase.lean)
proves this for every panel, including arbitrary starting phases
outside genuine queue launches.

The [sieve](../../../Rule30/TrackQuorumSieve.lean) cuts this down to at most
k+1 observations. Start with all N phases. Pick the first offset
where the first two remaining phases differ. Keep the smaller side
of the split. If that side reads one, move the sample by N/2 to turn
it into a zero. Each stage keeps at least one phase and no more than
half the previous count. One final [translation of the chosen
dates](../../../Rule30/TrackQuorumDates.lean) makes the surviving phase the
desired one.

[Phase.arbitrary](../../../Rule30/TrackQuorumProbe.lean) replaces the
two-photograph condition by **at most 3·|h|+3 zero readings on one
ray**. The temporal pattern has variable length. One reading at a
single tap cannot select a unique phase of modulus greater than two.
Moreover, if each rank can be read at most once, at arbitrary known
offsets, [Phase.missing](../../../Rule30/TrackQuorumRanks.lean) proves that
even one missing lower rank prevents such a test. This restriction
allows repeated readings of one rank to be a genuinely different
strategy. It does not exclude single-site tests between taps.

## Absolute dates and cost

The label z is a finite bit string interpreted least significant bit
first with a high one appended. Strip initial zeros and the first
one to obtain the candidate deletion word h. Thus every candidate
recurs at arbitrarily late dates. The [calendar](../../../Rule30/TrackQuorumCalendar.lean)
places the start at 24·8^|z|·mark(z). A candidate with excessive
output is skipped. For the others, place each data appointment
at its required phase modulo N and residue 1 modulo 3. Exactly
one of the three congruent dates in a 3N-strobe block has the
required residue. The block ends at start+3N−1.

The [strobe receiver](../../../Rule30/TrackQuorumFast.lean) uses one bit of
state and a period-three clock. The ordinary-tick detector above
fires exactly one tick after each strobe report. There is no clock
input to this final detector. The [schedule](../../../Rule30/TrackQuorumSignal.lean)
remains external. In particular, its finite search can inspect a
complete reference cycle of N phases to calibrate a candidate.
This calculation is independent of the installed word. No claim
of constant-time address calculation is made.

## Replays

```sh
lake build Rule30.TrackQuorumClockless Rule30.TrackQuorumRanks
python3 -m unittest discover -s tests -p 'test_track_quorum*.py'
python3 -m research track_quorum_fast --rules 0 --word 1 --steps 2
python3 -m research track_quorum_raw --rules 0 --word 1 --steps 2
python3 -m research track_quorum_raw --rules 1 --word 1 --steps 1
```

For rule table (0) and initial word 1, the winning label 110 encodes
the history 10. Seven data samples on ray −37 are all zero. The first
strobe report is at 136,703. P is 64, so the clockless detector first
reports at physical tick **8,748,993**, after reading site 8,748,997.
For table (1) and initial word 1 the negative replay stops at its
finite horizon without a report. Nontermination for this example
also follows immediately from the queue retaining the same one.

The [raw replay](track_quorum_raw.py) evolves a moving strip of
the literal patch on every tick. Clipping its western side is exact
because each moving cell depends only on itself and two cells to
the east. The blank exterior site is evolved too. No modulo-time
reduction is applied to the installed row. The tests independently
compare this strip against full light cones, compare the receiver
against the [strobe version](track_quorum_fast.py), and enumerate
every phase of several small calibration cycles.
