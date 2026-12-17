# Three writes to one comparison address

A single finite Rule 30 row compares two arbitrary binary strings.
Each input bit occupies one initial cell. On the **same ray** that
held the second operand, the first sample gives XOR, the next gives
equality, and the third combines that result with the preceding
packet's answer. A second copy of the comparison controls the final
write. A one-site change to that copy can change every remaining
answer.

A second layout on the same clock exposes two independent earlier
writes. The first chooses whether to invert the previous answer. The
other decides whether to keep the result or force a new value. Their
positions and the last XOR input can all be programmed before the
first tick. No site needs changing during either ordinary computation.

## Replay

    python -m research twin --compare 10110 10010
    python -m research twin --compare 10110 10010 --repair 2
    python -m research twin --program 10110 00100 01100
    python -m research twin --compare 10110 10010 --trailer
    python -m unittest discover -s tests -p test_twin.py -v

The first two rows differ at exactly one intermediate cell in the
diagnostic, on ray 117. Their final prefix reports are `11000` and
`11111`. The script shows sampled words in increasing ray order,
including the **pre-change** value at the edited time. The diagnostic
sets that bit to one after the sample.

The samples use the exact [inverse-scan identity](../ring_scan/README.md).
The dates grow exponentially with packet count. Python runs the
equivalent scan and separately checks shortened dates by literal
forward ticks on a 15-ray prefix.

## Coordinates and raw words

Ray `i` at tick `t` is site `t-i`. Write the input from the right
boundary toward the left, starting at site zero. All other sites
are blank. Use one seven-bit header and then any number `n` of
42-bit packets. The header is `10v0100`, with `v` the incoming bit.
For packet `k`, count offsets from ray `j = 7+42k`. Set
`w = 7+42n` and sample at the increasing ticks

    2^w - 1
    2^(w+1) - 2
    2^(w+2) - 3

In the moving frame a forward step is triangular, with output at
ray i equal to its old value XOR the OR of its two predecessors.
Any prefix of length d returns after 2^d ticks. Therefore these
three samples execute three successive inverse scans on the first w
rays. Replacing intermediate bits and waiting the same tick difference
executes the next inverse scan of the changed prefix as well.

The packet in increasing ray order is

    a100011b0011101111110101101100x11100101110

Here `a`, `b` and `x` occupy offsets 0, 7 and 30. For ordinary
comparison set `v=x=1`. Let `g = a XOR b` in a particular packet
and let `u` be the preceding prefix result. In the first packet use
`u=v`.

| Offset | Initial | First sample | Second sample | Third sample |
| --- | --- | --- | --- | --- |
| 0 | a | !a | !a | !a XOR u |
| 7 | b | g | !g | u XOR g |
| 19 | 1 | g | | |
| 20 | 0 | g | | |
| 26 | 1 | | !g | |
| 29 | 0 | | | !u OR g |
| 41 | 0 | | | u AND !g |

Blank entries are unconstrained by this table. The last value
`u AND !g` is one precisely when the two prefixes agree through
packet k. It supplies the next packet's `u`, including the write
back to that packet's original A address. The recurrence describes
the ordered calculation within one scan. The final answers are
sampled at one physical tick.

With `x` independently selected the last result is
`(!u OR g) XOR x`. The kernel proofs are `ordinary`, `stored`,
`equality`, `active` and `consumed` in the `Rule30.Twin` namespace.

## Independent control of the two writes

Use the same packet with `a=b=1`. To specify operands `h`, `e` and
`s`, initialize offsets 7 through 9 to `!h h h`, offsets 20 and
21 to `e !e`, and offset 30 to `!s`. The proof `raw_word` checks
this literal encoding and `end_blank` establishes its finite support.
Every packet has independent choices. The control layout uses
repeated copies of its operands.

| Offset | Initial | First sample | Second sample | Third sample |
| --- | --- | --- | --- | --- |
| 7 | !h | h | !h | u XOR h |
| 20 | e | e | | |
| 26 | 1 | | !e | |
| 41 | 0 | | | ((u XOR h) AND !e) XOR s |

Thus a zero reset bit e keeps the XOR, subject to the last optional
inversion. A one forces the result to s. The chain accepts infinitely
many possible finite lengths and every pattern of literal operands.
`unedited` and `actual_gate` identify the physical cells.

The two second-sample values at 7 and 26 are independent causes of
the third write. The proof `changes` permits arbitrary replacements
`m` and `d` there in every packet. With all other rays untouched,
offsets 7 and 41 then receive

    y = u XOR !m
    out = (y AND d) XOR s

This reruns the whole fold with the supplied bits. The comparator
has a particularly simple diagnostic. Replace the second-sample
value on offset 26 of the unique mismatching packet by one. All
reports from that packet onward change from zero to one, even though
the duplicate on offset 7 still indicates the mismatch. See
`single_change`, `override` and `repaired`.

## Continued effect on the growing region

Optionally append `10111011` before the zero tail. The original
packet rays have exactly the same values at **every** physical tick.
On the modeled tapes the first two scans end in zeros. The third
ends in a constant tail equal to the full computation's result. If
this is zero, the fourth ends in ones. Hence either result launches
the unbounded spatial periods of [the growing scan](../ring_scan/README.md),
with a one-pass difference in activation.

The claims about tails transfer to physical prefixes by the sampling
theorem. At any later scheduled sample r scans after the third, r
ordinary forward steps recover the result at every ray in the
measured region beyond the trailer. See `normal_track`, `boot_track`,
`machine`, `physical_tail` and `old_ticks`.

The fold has a single carried bit. All packets are present at tick
zero. A general mechanism for feeding arbitrarily many independent
answers into later programs on the same orbit remains open.
