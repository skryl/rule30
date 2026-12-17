# A generated head chooses the next arrival

The third head of [Penta Bridge](../../penta/bridge/README.md) drives a returning
[Switchback Fork](../switchback_fork/README.md). A high takes
the next available appointment. A low bypasses a complete block, with
no query and no pulses in that block, and takes the following one. The
two answers select different raw sites as well as different times. One
fixed column tells a listener when and where to read, and reports that
answer on the next visit.

**A common ultimately periodic western tail suffices** for every finite
repeating list of delay counts. Only a 29-bit source patch may differ
on the two initial tapes. East of the patch the initial row is zero.
The same construction also supports unbounded increasing waits on a
computable initial western row, without a periodicity proof for that case.
The waits are specified before the run. The decisions to take or skip
appointments are made during the run.

## Causality on one orbit

Use the cyclic table `0, 1, 001` on `10` or `01`. Exactly one of the
original two commands writes a singleton. On `10` this singleton is
zero and its later consumption empties the queue. On `01` it is one
and the queue enters a cycle. In both cases the third head is a physical
sample, at tick 2,776 and site 2,749, in the orbit of the installed row.
[SkipSteer](../../../Rule30/DoubleRelayBobbinTrackSwitchbackSkipSteer.lean)
proves both earlier Veil observations and the selected singleton write.
This is the three-command Veil example, distinct from the five-rule
Print sweep.

The initial strip at −8,801 through −28 and the entire controller
west of it are shared. At tick 7,163 site −1,638 holds the generated
head. A toggle only at the earlier sample (2,776, 2,749) passes through
4,387 open sites and reverses this bit, leaving everything strictly
west of the receiving pin unchanged. The same reasoning applies with
either original input. No receiver data are replaced after the edit.

With zero rotations in every block, the first two blocks give these
physical observations. Pulse dates below are the **starts** of the
two signatures at column −2,746.

| Original | Flip at 2,776 | Received | First two pulses | Next question (tick, site) |
|---|---|---:|---:|---:|
| `10` | no | 0 | 268,638 and 290,760 | 301,625 at −1,660 |
| `10` | yes | 1 | 79,609 and 100,563 | 154,405 at −1,638 |
| `01` | no | 1 | 79,609 and 100,563 | 154,405 at −1,638 |
| `01` | yes | 0 | 268,638 and 290,760 | 301,625 at −1,660 |

Arm the fixed column once at tick 7,163. The first complete pair
spaced by 22,122 means halt, one spaced by 20,954 means continue.
The first-pair theorem in
[SkipPatch](../../../Rule30/DoubleRelayBobbinTrackSwitchbackSkipPatch.lean)
requires no knowledge of the tape or the delay list. The toggle reverses
the first report. Later pairs report new raw bits, so applying that halt
interpretation to every subsequent pair would be incorrect.

## Recurrence and costs

The common firmware at each block starts with a 23,043-tick router on
saved labels 0, 3, 6. Its three outputs are 9, 3, 0 respectively.
Label 9 is dormant and returns 6 after the 124,199-tick body.
The dormant path runs through labels 14, 10, 9, 8 and 11. The two active
labels ask a question and return 0 or 3 according to the cell read.
Between router and body, three silent 22,147-tick twists per count
rotate 0 → 3 → 9 → 0. The complete block costs
`147242 + 66441 w(j)` ticks at block index j. Every duration is independent
of the incoming label.

On an active visit let j be the index of the block after saving the
answer. A high selects j and advances the index by one. A low selects
j+1 and advances the index by two. At the same visit, changing just
the answer adds `147220 + 66441 w(j+1)` ticks from the high option to
the low option. The 22-tick adjustment comes from the difference
between the two pin offsets. For `w(j) = j` the visit spacing and the
difference between the options both grow without bound on every
trajectory.

For a high report, sample −1,638 at the first pulse start plus 74,796.
For a low report, sample −1,660 at the first pulse start plus 32,987.
The last probe of the second signature precedes the decision by
at least 4,122 ticks. Both the dense signature and the sparse 24-probe
version have the same start times. There are no spurious pairs, even
across block boundaries. The next pair always repeats the sampled bit.
Only the first received question is identified here with a generated
cyclic-tag head. Nothing proves that later raw sites supply further
specified heads, or that those bits can all be set independently by
editing the initial data.

For a repeating list of k blocks let D be the sum of the first k
block costs. The strict west of the internal frame repeats after D
ticks, even when a different appointment is taken. Birch's temporal
column argument then bounds the initial western transient plus period
by `2^(2 (35494 + D)) + 1863` for both Penta installs. This is a
proved existence bound. The replay constructs just the exact finite
backward cone needed for its sampled times.

## Verification

```sh
lake build Rule30.DoubleRelayBobbinTrackSwitchbackSkipPatch
make preload_fast orbit_fast
python3 -m research double_relay_bobbin_track_switchback_skip
python3 -m research double_relay_bobbin_track_switchback_skip --waits 0 1 0
TRACK_SKIP_FULL=1 python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_switchback_skip.py
```

The tests check all four trials through tick 329,094 and then through
542,777 with one nonzero rotation count. They test raw labels and
contacts, compare both signatures on the full sampled column, and
check the observed pairs against prior raw answers. No test injects
the generated bit as input to a separate run.

* [Skip](../../../Rule30/DoubleRelayBobbinTrackSwitchbackSkip.lean) and
  [SkipStock](../../../Rule30/DoubleRelayBobbinTrackSwitchbackSkipStock.lean)
  certify the router, bypass, rotations and common western supply.
* [SkipGate](../../../Rule30/DoubleRelayBobbinTrackSwitchbackSkipGate.lean) and
  [SkipRun](../../../Rule30/DoubleRelayBobbinTrackSwitchbackSkipRun.lean)
  certify single-cell steering, exact all-time reports and self-timed
  question recovery.
* [SkipPeriod](../../../Rule30/DoubleRelayBobbinTrackSwitchbackSkipPeriod.lean)
  proves the block return and growing-gap alternatives.
* [SkipPilot](../../../Rule30/DoubleRelayBobbinTrackSwitchbackSkipPilot.lean)
  constructs the shared Penta receiver and preserves the source rays.
  SkipSteer and SkipPatch give the intervention, first report and common
  tail results above.
