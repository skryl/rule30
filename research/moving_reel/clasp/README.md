# A local halt alarm for one counter instruction

Take any finite two-counter program `p` and any configuration `s`.
A single finite Rule 30 installation gives the exact equivalence

```text
0011 ever occurs at sites −2 through 1
    ⇔  the state after one instruction is stopped.
```

The detector runs **at every tick from zero**, including initialization
and the entire future after data transmission. A stopped input stays
stopped and also triggers the alarm. On a live successor the same
station delivers the complete successor word while remaining silent
forever. [ClaspRun](../../../Rule30/MovingReelClaspRun.lean) proves both claims.

**This covers one instruction.** To run another, the [Needle](../needle/README.md)
output still has to be returned to the input interface and reinstalled.
An infinite nonhalting or halting program cannot yet be tested on one orbit.

## The externally supplied word and instruction

The input has `2^x` copies of X, `2^y` copies of Y and one label q.
The installer reads this last letter, looks up `p(q)`, and uses that
table entry to choose a fixed substitution for every letter. For each
possible jump it also looks up whether the destination instruction is
halt. Thus the seed is specialized to the **current** instruction.
There is no instruction count, execution deadline or chosen jump.

For an X test, omit the first X. It exists at every legal magnitude.
For a Y test, omit the last Y. Every remaining tested token carries
the nonzero destination's live bit. Each other token contributes an
idle slot. The final slot always carries the zero destination's live
bit. For increment both alternatives are the sole destination. For
halt both are low. The [gate](../../../Rule30/MovingReelClaspGate.lean) has
exactly `n−1` slots for a word of length `n`.

This layout has an important limitation. A register at zero has one
mandatory token and no extras. A positive register has extras. These
are positional data in the supplied word. The automaton has yet to
generate those candidate slots from a previous output on its own.

## What the receiver does

The first nonidle [Ballot](../ballot/README.md) candidate wins.
A low candidate reports unless the marker at site 9 has already
been set. A high candidate sets it. In particular, a nonzero jump
can physically suppress a later zero-branch halt candidate, even
though that candidate reaches the same sites.

At slot `i`, sites 5 and 3 at tick `143i+132` carry presence and
value. For a low winner the first alarm is at `143i+163`. For
example, if X is tested with a live nonzero jump and a stopping
zero jump, input `X Y q` triggers at tick 306. Input `X X Y q`
sets the marker in the first slot, rejects the later low and
transmits `X Y` followed by the live label.

## Output and checks

After a high win the first sequence **low, high, idle** identifies
the beginning of the data. [ClaspScan](../../../Rule30/MovingReelClaspScan.lean)
proves the first complete header can be recognized at exactly
`n+2` slots from the start, without knowing n in advance. This
143-tick sampling clock is used only to read the output. It has no
role in the four-cell halt test.

Data bits arrive on site 3 at the same offset in each later slot.
Every low data bit is a genuine rejected challenge. Needle's even
frames carry the new letters and an end symbol. The old word is
archived on odd frames. The [initial code](../../../Rule30/MovingReelClaspInjective.lean)
is injective even for inputs that stop before the archive arrives.

With `m` program labels the installation uses at most
`n+2 + (floor(log₂(m+3))+2)(6n+4)` slots. For `L` slots the only
possible changes to the fixed period-143 background lie in
`[−40−4576L, −40]`.

```sh
lake build Rule30.MovingReelClaspInjective
python3 -m research moving_reel_clasp
python3 -m research moving_reel_clasp --pc 2
python3 -m unittest discover -s tests -p test_moving_reel_clasp.py
```

The replay monitors every tick through the transmission and checks
the sampled header, marker and bits. It uses a bounded light cone
unless given `--full`. Infinite silence is a Lean result.
