# A write and a later read for every Weave output digit

[Weave](../bobbin_weave/README.md) turns binary word sweeps into
eight cyclic-tag phases. [QueueRun](../../../Rule30/DoubleRelayBobbinWeaveQueue.lean)
places any such program and any input word starting at global bit 0
on one Rule 30 orbit. The finite patch has blank exteriors on both
sides. The externally restarted moving Queue reader reports iff some
sweep leaves the tape empty.

## Four raw samples

Split the output of any sweep as `x b y`, where b is a single digit.
There are four physical samples on this same orbit, in strictly
increasing ordinary tick order.

| Moment | Sample | Source effect when high |
| --- | --- | --- |
| Active A record, offset 2 | 1−b | Append X0 |
| Same record, offset 3 | b | Append X1 |
| Next sweep, offset 8·length(x) | 1−b | Append the branch for 0 |
| One command later | b | Append the branch for 1 |

[QueueRun.feeds](../../../Rule30/DoubleRelayBobbinWeaveReread.lean) gives the
actual position of the active A record in the intermediate script.
Immediately after its pair, the remaining unprocessed script is
followed by the encoding of x and then Xb. The next sweep reads this
same b after all of x. The two physical samples per pair are
complementary. The proof allows the other letters and all output
lengths to vary without bound.

For command j and authenticated opening u, let P be the panel period.
[The bit](../../../Rule30/DoubleRelayBobbinWeaveTap.lean) is sampled at tick
`t = u + P * skip(3j,false)` at site `t + tap(3j+1)`.
[QueueRun.reread](../../../Rule30/DoubleRelayBobbinWeaveOrder.lean) proves the
strict time ordering. An external reader still identifies the moving
openings. The result has no stationary detector and makes no claim
that a physical edit to a sampled site would preserve the later run.

## The leading one changes writer

Use the growing Prefix program with starting word `1::u`. The leading
one reappears at each sweep. The current control bit p selects
one of two writers at offsets 3 and 47 **in source commands after
the intermediate generation begins**. These offsets are independent
of the word length and the sweep number.

| p | Raw head at 3 | Raw head at 47 | Offset writing X1 |
| --- | --- | --- | --- |
| 0 | 1 | 0 | 3 |
| 1 | 0 | 1 | 47 |

[The writer](../../../Rule30/DoubleRelayBobbinWeavePulse.lean) appends the
first X1 before any other new digit. Both samples precede the two
leading X1 reads of the next sweep. The decision thus changes the
physical write time relative to this generation.

[A leading one](../../../Rule30/DoubleRelayBobbinWeaveLeading.lean) is compatible
with every n-bit trace on the next n controls using just n additional
input letters. Extending the desired trace by either final bit gives
two distinct candidate tapes. Equal leading bits would force equal
suffixes by the running-XOR observation theorem, so exactly one starts
with a one. [Pulse.arbitrary and Pulse.changing](../../../Rule30/DoubleRelayBobbinWeaveChoices.lean)
give the raw sample patterns and their non-eventually-periodic
continuation on every such input. All these leading-one runs are
infinite.

## Check

```
lake build Rule30.DoubleRelayBobbinWeaveChoices
python3 -m research double_relay_bobbin_weave_queue 101 --rounds 4
python3 -m unittest discover -s tests -p test_double_relay_bobbin_weave_queue.py
```

The [Python replay](double_relay_bobbin_weave_queue.py) checks literal
cyclic-tag commands through the next sweep's reads. For 101 the first
four writer offsets are 3, 3, 3, 47 at tape lengths 3, 9, 27, 81.
The moving Rule 30 statements are Lean proofs. The replay does not
simulate the large physical orbit.
