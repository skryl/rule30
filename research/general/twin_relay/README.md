# One gate writes the next command

A single Rule 30 orbit executes an unbounded sequence of Boolean gates.
Each gate writes one result and its complement at two different positions.
The complemented copy is a physical cell that supplies the state input to
the next gate. A second input comes from the new packet. The packet can
use any of the 16 Boolean truth tables.

For a finite program all input rows have the same two periodic tails. One
initial patch of at most `9 + 77n` rays loads the initial state and the
`n` packets. After the last packet the state inverts at every stage forever.
All the gate equations hold on the original, unedited orbit. There are
separate theorems testing the effects of changing individual cells.

This construction carries **one Boolean state**. The gates receive their
other operands in order from a stream encoded in the initial row. There is
no general read/write tape, cyclic append operation, or proof of Turing
universality here.

## What to measure

Number rays from zero, starting at the right edge. Ray `i` at physical
time `t` means site `t - i`. The schedule is independent of the program
and its answers.

```text
clock(0) = 0
clock(r) = 2^(80 + 24r) - r   for r > 0
tick(k)  = clock(3k)
i(k)     = 5 + 71k
```

Write `u` for the state at stage `k`, `b` for the new operand, and
`u' = f(u,b)` for the next state. With `i = i(k)`, the gate format gives
the following raw readings.

| Ray | tick(k) | clock(3k+1) | clock(3k+2) | tick(k+1) |
|---|---|---|---|---|
| i | ¬u | | | |
| i+11 | ¬b | b | ¬b | u XOR b |
| i+45 | | | | u' |
| i+71 | 0 | | | ¬u' |

The third write at `i+11` depends on the incoming state even for a
constant gate. The cell at `i+71` is exactly the next command address.
A separate literal NAND format has `b` at `i+4` and uses a different
sequence at `i+11`. Its result and command have the same addresses.

In [Rule30/TwinRelay.lean](../../../Rule30/TwinRelay.lean), theorem `machine` in
namespace `Rule30.Twin.Loop` states the result in physical coordinates
for the project's `Encoding`. The helper theorems `gates`, `marks` and
`nand_actual` give the detailed gate equations.

## Why a packet can write its successor

In the right-moving frame with blank right exterior, one forward step is

```text
H(x)[i] = x[i] XOR (x[i-1] OR x[i-2])
```

Missing inputs are zero. Every width-`w` prefix returns after `2^w`
steps. Therefore at `clock(r)` the first `80+24r` rays read as `r`
inverse scans of the initial row. The theorem `clock_read` uses the
prefix return theorem from [RING_SCAN.md](../ring_scan/README.md). The schedule
increases strictly. It places every sample above inside the proven
prefix.

One inverse scan is a three-state transducer. It starts cold and emits
one precisely when the new state is hot.

| Incoming | Read 0 | Read 1 |
|---|---|---|
| Cold | Cold | Hot |
| Warm | Hot | Cold |
| Hot | Hot | Warm |

Let `T` be three inverse scans. The triple at a cut records the three
states after scanning the portion before that cut. Write C, W and H
for cold, warm and hot. The following strings are listed in ray order.

1. The prefix `10011` gives the triple `(C,C,H)`. Reading `(¬u)100`
   then gives `(H,C,C)` for zero or `(H,C,H)` for one. Call the latter
   pair of possibilities `ready(u)`.
2. A [42-bit packet](../twin/README.md) takes `ready(u)` to `ready(u')` and
   emits `u'` at its last position. The literal format uses
   `a100011b0011101111110101101100x11100101110` for the update
   `(¬u OR (a XOR b)) XOR x`. Fixing `b=1` and `x=0` gives NAND of
   `u` and the single raw cell `a`.
3. The key `1010111010100010001000100` preserves `ready(u')`.
   Its output is `0101000001011000010110000` for zero and
   `1000101110000101100001011` for one. **Either output brings all
   27 possible incoming triples to (C,C,H)** at the next application
   of `T`. This eliminates any dependence of the next incoming triple
   on the earlier history. The two checks are `emits` and `sync`.
4. Reading `0011` now emits the new command `(¬u')100`. Either value
   leaves the old scan in the same triple `(C,H,C)`. Hence a single
   encoding of the remaining payload works for either result.

For a general gate, start the 42-bit packet with both literal inputs
set to one. Put `¬h,h,h` at offsets 7 through 9, `e,¬e` at 20 and 21,
and `¬s` at 30. This computes `((u XOR h) AND ¬e) XOR s`. Given
`f` and fresh data bit `b`, choose

```text
h = b
e = [f(0,b) = f(1,b)]
s = f(b,b)
```

These fields only require the selected truth table and its fresh bit.
If both entries agree, the output is their common value. Otherwise
`u XOR b` says whether to complement the entry for `u=b`.

## Why the initial tails are periodic

Let `back(q,y)` invert a scan with incoming state `q` on the desired
output `y`. For cold it is the forward map above. For hot the first two
bits are complemented from `y`, followed by the ordinary forward map.
Define `prepare` by taking back a cold scan, a hot scan and a cold scan.
For a script `p` let `stream(p)` satisfy

```text
stream(p) = packet(p[0]) ++ key ++ 0011 ++ prepare(stream(tail p))
input     = 10011 ++ (¬v)100 ++ stream(p)
```

The symbols `++` mean concatenation. The first 71 bits of the stream
come directly from the first instruction. Each later bit depends on
strictly smaller indices of the stream for the remaining instructions.
This defines any finite requested prefix. The initial row sets site
`-i` to `input[i]` and all positive sites to zero.

The theorem `Entry.transfer` proves the same command and stream layout
at the next address with the new state and the remaining instructions.
It applies to any script. The proof of periodicity imposes an additional
hypothesis on that script. Beyond the first six sites, `prepare` uses
only the current bit and six preceding bits. For a script with period
`d`, iterating the recursion `d` times gives a deterministic recurrence
with memory `77d`. By the first repeated memory window, the stream
has an onset and a positive period whose sum is at most `2^(77d)`
(theorem `periodic`).

With the default repeated inversion instruction, every finite list
of length `n` agrees with the same background from ray `9+77n` onward
(theorem `stock`). The chosen position of the left period in
`Stock.encoding` is aligned by padding, and `Stock.row_eq` proves
the resulting row is exactly the one above. Literal NAND with all
subsequent operands one has its own fixed periodic background.

## Tests of causation

The following statements distinguish interventions at a sample from
comparisons of two ordinary orbits.

* `feedback` and `one_cell` replace just the command at `tick(k)`,
  keeping the rest of that row. The new value supplies the state input
  to both the answer and the next command at `tick(k+1)`. In the
  literal format, `settings` allows independent replacements at offsets
  0, 4, 11 and 34. Theorem `every_packet` proves the write at offset
  11 distinguishes the two command values for every instruction.
* `localized`, `retains` and `future` compare runs initialized at zero.
  A patch confined to rays `i(k)` through `i(k)+6k` can set the command
  at stage `k`. The earlier rays keep their entire histories. In the
  observed prefix at this stage, only the command can differ. All
  subsequent gates consume the altered state with the original program.
* `persistent` and `later_writes` compare an all-one literal NAND stream
  with one zero operand at any chosen stage `k`. For a suitable common
  starting bit, the entire observed prefix at stage `k` differs only at
  raw operand ray `i(k)+4`, and **every later command** differs. For
  each `j>k`, the two runs also disagree at ray `i(j)+11` at the end
  of packet `j`. The physical initial change for the one operand is
  confined to `i(k)+4` through `i(k)+4+6k` by `cell_extent`.
* For a direct intervention at the sampled tick, `sustained` proves
  propagation through an arbitrary prescribed number `h` of subsequent
  commands on the all-one NAND stream. It uses the retimed samples
  `slow(h,k) = tick(h+k)+3h` so the entire requested window is covered
  by the return theorem.

## Run an example

```sh
python -m research twin_relay --ops 786E --data 1101
python -m research twin_relay --nand 111111
python -m research twin_relay --nand 111111 --flip 2
python -m unittest discover -s tests -p test_twin_relay.py
```

A hex opcode has truth-table bit index `u+2*b`. The example runs NAND,
AND, XOR and OR, starting from one. Its results are `0001` followed
by two default inversions. The optional flip selects a zero-based
command for a diagnostic using the retimed samples.

The script computes the exact inverse-scan representatives of the
reported rays. For an independent forward replay, run
`python -m research twin_relay --direct`. This example has a shorter return on
its particular 78-ray prefix. The program runs all 67,108,864 forward
steps there, checks that the prefix returns, and compares the entire
prefix three steps before the return to the three inverse scans.
