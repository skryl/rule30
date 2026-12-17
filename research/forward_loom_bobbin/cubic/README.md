# A cubic delay for an arbitrary Bobbin input

[Clock](../../../Rule30/ForwardLoomBobbinCubicClock.lean) ·
[Size proof](../../../Rule30/ForwardLoomBobbinCubicBound.lean) ·
[Whole-tape theorem](../../../Rule30/ForwardLoomBobbinCubicReplay.lean) ·
[Replay](forward_loom_bobbin_cubic.py) ·
[Tests](../../../tests/python/forward_loom_bobbin/test_forward_loom_bobbin_cubic.py)

The five ordinary [Bobbin rules](../fifo/README.md) can release
k copies of residue 3 at the end of sweep 2n using **at most 35n³+k
initial residues**. The cursor returns to zero at every intermediate
boundary. All k copies share the same two control regions. Each extra
copy takes one more initial residue, independent of n.

| Sweeps | Initial residues for one pulse | Proved upper bound | Repeated one-sweep substitution |
| ---: | ---: | ---: | ---: |
| 2 | 11 | 36 | 31 |
| 6 | 116 | 946 | 19,531 |
| 10 | 296 | 4,376 | 12,207,031 |
| 20 | 1,206 | 35,001 | 119,209,289,550,781 |
| 200 | 469,641 | 35,000,001 | (5²⁰¹−1)/4 |

The last column counts the [original delay](../../../Rule30/CyclicScanBobbinCircuitRun.lean)
on one active digit. The new bound is on initial size. A sweep reads a whole queue, so a
sweep count is different from a binary command count.

## Run the original binary source

```sh
python3 -m research forward_loom_bobbin_cubic 010100001 --delay 8 --extra 1000
python3 -m research forward_loom_bobbin_cubic 010100000 --delay 8 --extra 1000
python3 -m unittest tests.python.forward_loom_bobbin.test_forward_loom_bobbin_cubic
```

The two installations both have 6,265 binary cells. Changing the last
input bit changes one cell. After nine sweeps the FIFO and write position
agree with the respective original nine-bit tape. At the next boundary,
both the literal queue and command phase agree with that original run
after it has read its nine inputs.

| Original word | FIFO ready | Full copy | Queue at copy | Later behavior |
| --- | ---: | ---: | --- | --- |
| 010100001 | 22,020 | 22,054 | 0010000 | empties |
| 010100000 | 21,980 | 22,009 | 001000 | stays live |

See [Conjoin](../../tag_relay_apex/conjoin/README.md) for the original choices.
Only the sweep count is fixed here. The command dates depend on the
data. Lean proves agreement at **every** subsequent command and both
directions of exhaustion for every binary input. The proof also checks
that the compiler keeps the exact list of variable occurrences, in
order. The replay uses the original five binary appendants and checks
the residue FIFO at each boundary.

## How the two control regions work

A digit is the position of a pending one modulo five. Only digit 3
changes the write position, adding one, and it emits no high. At write
position zero, digits 0, 1, 2 become 0, 2, 1. Any word of these
passive digits comes back in place after two sweeps.

For n positive, use the form `3 L 0^k R 3333` with L and R passive.
Start with L = 1 and R = 1111. Consuming the first 3 shifts the
cursor to one. The first sweep gives `3 1^k 3333`. The second leaves
exactly k threes and resets the cursor. The same control regions work
when k is zero.

To combine delays of 2a and 2b sweeps, replace the two active ends of
the second word by the first timer delivering one and four threes.
After 2a sweeps the whole second word is present, since its passive
middle has returned in place. A [two-sweep wrapper](../../../Rule30/ForwardLoomBobbinCubic.lean)
then restores the required initial form. For an arbitrary digit to be
emitted after two sweeps, the wrapper uses the following passive code.

| Target | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| Code | 111011 | 2 | 0 | 101111 | 110111 |

The wrapper starts with 3 and ends with 3333. Inside it, a whole central
run of zeros uses `111 0^k 11` together, keeping the k slots intact.
The combined delay is 2(a+b+1). Splitting a and b as evenly as possible
gives the cubic bound. [Cost](../../../Rule30/ForwardLoomBobbinCubicCost.lean)
charges 5, 1, 2, 5, 5 to the respective digits. Encoding a word
multiplies this cost by at most 5/2. With W equal to the cost of L and R
plus 30, the combination satisfies 2W ≤ 5(2Wₐ+Wᵦ). Each child uses at
most half the requested number of sweep pairs.

## Arbitrary delays and tapes

[Route](../../../Rule30/ForwardLoomBobbinCubicRoute.lean) adds odd delays by
releasing one and four threes around a run of passive ones.
[Bank](../../../Rule30/ForwardLoomBobbinCubicBank.lean) directs each slot to
any requested output digit. [Input](../../../Rule30/ForwardLoomBobbinCubicInput.lean)
adds a final independent group releasing the desired write position.
For delay parameter d, the launch follows d+1 sweeps. With
L(t) = 70⌊t/2⌋³+5 and input length m, the compiled binary length is at
most 5((2L(d+1)+6)m+L(d)+4).

The construction can delay an input of unrestricted length. It does
not provide a perpetual supply of new gates. Other sources of growth
in the [formula compiler](../../cyclic/scan_bobbin_circuit/README.md), including
repeated copies of subformulas, remain. These are statements about the
cyclic tag source. They do not establish a stationary Rule 30 alarm.
