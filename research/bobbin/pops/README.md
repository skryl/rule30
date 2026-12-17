# A finite test for repeating high commands

Use the original five cyclic tag rules, in order `10000`, `00100`, `01000`, `0`, `00110`. At any binary command boundary, keep each pending one’s absolute position modulo five, along with the next write position modulo five. These are the high FIFO and its write phase. The **high command stream** lists the residue of each one at the moment it reaches the front. Zeros advance the binary clock and produce no entry in that stream.

Suppose there are **L > 0** pending highs. For any **n > 0** the following conditions are equivalent.

* There are at least L + 3n high commands ahead, and those commands repeat with period n.
* After n high commands the entire high FIFO and write phase have returned.

At the binary command where the current bits have all been consumed, the whole binary queue and command phase then cycle forever. The period D equals the total length of the appendants of those first n high commands, with n ≤ D ≤ 5n. Every later queue has length at most 5(L + n). Neither period needs to be minimal.

For example, `000000100000000` starts with the single high residue 1. The high commands alternate 1 and 2. The original queue of 15 bits shrinks before the exact ten-command binary cycle starts at command 15. In contrast, `001011100000` starts with L = 4. Its first fourteen high commands are `2401340 2401340`, but the next is 1. Two copies alone can mislead.

## Why the test works

Let m be the number of highs emitted by the first n pops. Since m ≤ 2n, the observation includes at least m + n children of the initial stream. Issuing the same commands again translates every child by the same write-phase change d. Comparing the overlapping children gives f(i + m) = f(i) + d modulo five throughout the proposed periodic stream f.

If d is nonzero, five successive translations visit every digit. Their five production counts sum to five. Summing over one period forces m = n, hence d = 0 after all. Now m is also a period. Zero output would exhaust the queue. Double output requires only 4s, which emit two different digits. In the remaining cases, m ≠ n would give a shorter positive period m or m − n. Descent proves m = n, and the pending FIFO is determined by the next L pops.

## How much can a local reader predict?

The [growing ordinary input](../loop/README.md) is `00000010010000`. Its first 30 high commands require 24 states of an autonomous generator emitting one command per step. The first 300 require 281. These finite counts come from matching all possible prefixes and cycles.

More generally, in **any** unbounded five-rule queue, tails starting at i < j disagree by an index strictly below L + 3j on the later tail, measured from the chosen cut. Consequently an M-state reader of a periodic signal of period P emitting up to B commands per observation matches strictly fewer than L + 3MPB commands. Silent observations and variable packet lengths are allowed.

On the growing input, L = 2 and sites 2558 through 2563 sampled every 69,537 ticks have P = 3. Thus the bound is **2 + 9MB**. The [stationary family](../lanes/README.md) has the same period after the first return on every surviving preparation, even including all four slots and the admitted bit. A reader of the growing spatial record is outside this restriction. These results leave changing controls with a nonperiodic source of information open.

## Reproduce

From the repository root run

```sh
lake build Rule30.BobbinPopsResult
python3 research/bobbin/pops/bobbin_pops.py --highs 300
python3 research/bobbin/pops/bobbin_pops.py 000000100000000 --period 2
python3 -m unittest discover -s tests/python/bobbin -p test_bobbin_pops.py -v
```

The [Lean root](../../../Rule30/BobbinPopsResult.lean) states the test, binary recurrence and reader bounds. [Reader](../../../Rule30/BobbinPopsReader.lean) proves the variable packet result. [Display](../../../Rule30/BobbinPopsDisplay.lean) connects it to actual Rule 30 observations. The [Python check](bobbin_pops.py) runs the source at arbitrary binary cuts and computes exact finite generator sizes. The [tests](../../../tests/python/bobbin/test_bobbin_pops.py) compare both queue representations exhaustively through six input bits and all five phases.
