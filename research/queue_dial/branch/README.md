# Reading the first generated one

The [Solo installation](../solo/README.md) can choose between **two
different live cyclic tag commands**. One fixed detector inspects the
same 75 cells every ordinary tick, starting at initialization. Its
first pulse coincides exactly with the first generated one reaching
the head. It uses the existing installation unchanged.

For the eight inputs of [Dial Tri](../tri/README.md), the original
eight symbols are consumed before the generated tape
`c 1111 !b 01 !a` comes to the front. When c is one, command 8
consumes that one. When c is zero, the detector skips command 8
and pulses at command 9, after 768 more Queue strobes or 86,016 more
Rule 30 ticks. Command numbers start at zero.

| Generated prefix | Command | Appendant | Site 18 | Site 24 | Site 34 | Site 35 |
| --- | ---: | --- | --- | --- | --- | --- |
| 11 | 8 | 0 | !a | !b | 1 | 1 |
| 01 | 9 | 0 | !(a XOR b) | b | 0 | 0 |

Site numbers are relative to the current tick. The last four columns
give **raw cells**. At command 8 the head is at tap 9, site 35.
At command 9 it is at tap 10, site 34, with inverted polarity. The
logical head bit at each first pulse is one. The logical symbols at
taps 17 and 14 stay !a and !b across both cases, even as their
physical representation changes.

## Detector

The clock test accepts 16 fixed patterns on the other 71 sites. At
an accepted row the answer is

```
(site18 AND site24) XOR site34
```

This computes the majority of a, b and c on both routes. Consequently
there is a high pulse exactly for the four inputs that eventually
empty. The first pulse repeats every 67,108,864 ticks. Low inputs
remain silent forever. On diagnostic copies, even arbitrary edits
of all four sites leave clock acceptance unchanged and the output
still follows the displayed gate.

## Scope

The marker recognizes two possible command locations on eight
prepared paths. The pattern set was derived from those paths. It
does not infer an arbitrary command number or support arbitrary
programs. In particular, the guard can correlate with c through
other cells. Skipping the zero is a proven timing property of the
unmodified orbits, without a claim that editing the head can steer
the clock. The pulse predicts eventual halt while the tape is live.
The moving window still has a finite periodic orbit.

## Verification

* [Kernel checks of the pattern set](../../../Rule30/QueueDialBranchFilm.lean)
* [Cyclic visits](../../../Rule30/QueueDialBranchGuard.lean) and
  [all ordinary ticks](../../../Rule30/QueueDialBranchSelect.lean)
* [The live heads, parser and exact tap positions](../../../Rule30/QueueDialBranchHead.lean)
* [Locality, diagnostic edits and encoding](../../../Rule30/QueueDialBranchResult.lean)
* [Independent packed replay and literal masks](queue_dial_branch.py)

```sh
lake build Rule30.QueueDialBranchResult
python3 -m unittest discover -s tests -p 'test_queue_dial_branch.py'
python3 -m research queue_dial_branch --full 110
```

Omitting `--full` checks both possible contact words per input
starting at command 8. The full replay starts at installation and
runs for the full 134,217,728 ticks of the moving strip.
