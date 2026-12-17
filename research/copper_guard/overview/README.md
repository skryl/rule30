# Copper Guard

A marked cyclic tag command can generate a packet that identifies its
own boundaries in the queue. For any given surviving word the post-write
response at a single physical column arrives at a common time across
**all** branches. A genuine Queue command and the old end address still
have to be identified. Universality remains open.

## Logical tape

| Packet | Meaning | Effect of its four pops |
| --- | --- | --- |
| `0010` | 0 | Append nothing |
| `0011` | 1 | Append the encoded source rule, or `1110` in the marked phase |
| `1110` | flag | Append `1110` twice |

For each source rule, compile four rules in order. The first two write
the flag, the third is empty and the last is the encoded source rule
with the marked rule replaced by the flag. As usual only a popped one
fires a rule. Every packet contains a one in its third position, where
the compiled table always does nothing.

[Window](../../../Rule30/CopperGuardWindow.lean) proves the three packets are
comma-free. A match of **any** packet anywhere in a rendered mixed
string identifies an actual packet and its exact starting boundary.
The finite enumeration in [copper_guard.py](copper_guard.py) finds
0, 0, 0 and 28 comma-free binary triples at lengths 1 through 4. Only
one length-four triple has data words of the form `00x0`, `00x1` and
a control of the form `11y0`.

[Code](../../../Rule30/CopperGuardCode.lean), [Cycle](../../../Rule30/CopperGuardCycle.lean)
and [Onset](../../../Rule30/CopperGuardOnset.lean) prove that if the first marked
one is read at source step `i` (zero-based), the first occurrence of
`1110` is after exactly `4i+4` compiled pops. It persists even between
packet boundaries since the first pop of a flag already writes a full
copy. If the source never reads a marked one, the flag never occurs.
This statement is about the **decoded tape**.

## Physical response

For a surviving word `u` at address `j`, let `k = j + 3 |u|`. Start
at the physical row for `u ++ v` after the write. For every possible
output `v`, including the empty word, the first subsequent clearance
of rank `k+1` occurs at the same delay in panel strobes

```text
d = 2^(k+1) − launch(j, u).
```

At that instant the stream age is `2^(k+1) (body(v)/2 + 1)`. The
parenthesis is odd for every ordinary output. For the flag it is
1244, divisible by four and no higher power of two. Thus the first
westward contact has rank `k+1` for ordinary outputs and `k+3` for the
flag. Only the latter lets a westbound `01` pair pass the test at
rank `k+1`. [Return](../../../Rule30/CopperGuardReturn.lean) proves this for
every panel with [CopperFront](../../../Rule30/CopperFront.lean).

Let `r` be the rank `k+1` tap and `D` its distance from the source.
At tick `T = P d + ceil(D/2)` after the write, the single cell at
`r + T` is one iff the output is the flag. Every earlier tick at that
**same column** agrees across all branches. For each `0 ≤ t ≤ T`,
a separate experiment that flips just site `r+t` at tick `t` reverses
the verdict. [Column](../../../Rule30/CopperGuardColumn.lean) separates this
counterfactual from ordinary evolution.

[Gate](../../../Rule30/CopperGuardGate.lean) connects the bit to the actual
installed program. Among verified Queue visits the first command
producing a high response is exactly command `4i+3`. This uses the
existing [Siren](../../compass/siren/README.md) event chain, the scan locating the
old end and the first subsequent clearance at that address plus one.
Neither that qualification nor the address is supplied by the local
bit. There is no claim of a fixed global detector.

## Independent finite checks

```sh
lake build Rule30.CopperGuardGate
python3 -m research copper_guard
python3 -m unittest discover -s tests -p test_copper_guard.py
```

With the native `orbit_fast` executable, the compact panel of period
32 starts from `11` on zeros. It validates the response for `j=0` and
an empty survivor, using post-write rows of one orbit and no program
header. The physical site is the start tick plus 24 for each case.

| Output | Start tick | Pair at +38 | Cell at +39 |
| --- | ---: | --- | --- |
| empty | 33 | 11 | 0 |
| 0010 | 79009 | 11 | 0 |
| 0011 | 111777 | 11 | 0 |
| 1110 | 79585 | 01 | 1 |

The first 39 column samples agree. Independent scalar replay of all
four clipped cones reproduces the observations. All 160 individual
flip experiments reverse the final cell. These finite checks cover
a compact response, separate from the general Lean proof.
