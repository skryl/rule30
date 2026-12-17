# A scheduled zero test with a usable result

[Run the zero case](https://rule30.computer/#circuits?demo=clocks&mode=zero&word=%2B-&t=3540) · [Run the positive case](https://rule30.computer/#circuits?demo=clocks&mode=zero&word=%2B%2B&t=3552) · [Watch the countdown](https://rule30.computer/#circuits?demo=clocks&mode=countdown)

A 27-cell clock turns a delay of arbitrary size into a **trit that
another instruction can consume**. The same initial program can take
two different amounts of time depending on the answer. The orbit runs
unaided from tick zero. Both backgrounds can be blank.

This test uses up the count. The read time depends on the size of the
input program. A general machine still needs a way to preserve and update
unbounded storage, to repeat these operations indefinitely and to signal
a halt.

## Two runs of one program

```sh
python3 -m research zero_test signed +-
python3 -m research zero_test signed ++
```

Start with a word over `+`, `-` and `.`. Let $h$ be the number of pluses
minus the number of minuses. Signed mode assumes $h\ge0$ at the end.
Intermediate totals can be negative. For these two inputs the initial
clock and the bits preparing the next two packets are identical.

| Event | Input `+-` | Input `++` |
| --- | --- | --- |
| Test at tick 3,108 | Trit 0 at site 3,108 | Trit 1 at site 3,108 |
| Swap 1 and 2 at tick 3,324 | Trit 0 at site 2,998 | Trit 2 at site 2,998 |
| Timed swap | Trit 0 at tick 3,540, site 2,888 | Trit 1 at tick 3,552, site 2,900 |

Here `B` is the trit swap and `P` is its slower variant on input 2.
Together they take **432 ticks for zero and 444 for positive**.
The extra twelve ticks come from the actual trit read by `P`.
Replace `BP` with any finite [weighted packet program](../weighted/README.md).

```sh
python3 -m research zero_test signed +. --future APMNB
python3 -m research zero_test square -- -.
```

Square mode drops the sign restriction. It uses a [product of two copies
of the count](../../../Rule30/Square.lean), so the tested quantity is $h^2$.
The output trit is zero exactly when the two counts match. The encoder
copies and rearranges the input according to the letters, without
evaluating either count.

## The physical collision

Use the frame whose coordinate $i$ represents physical site $i+t$ at
tick $t$. One beat is twelve ticks. The 27-cell header starts at
coordinate zero. The following two B **tiles** provide a 40-cell guard.

```text
         future program    | header                      | guard | timed packets | trit
… 0 0 0  inverse of target | 101101111000000111000111111 | B B   | ← read order  | 1  0 0 …
```

While the guard stays intact, the header repeats every 32 beats.
Three beats after each return its first 16 sites form trit 1. If the
reader reaches the guard with trit 2 at the return, the same three
beats instead produce trit 0. The first eight cells of the two answers
coincide. Offset 8 distinguishes them.

| At the sampled tick | First 16 cells | Offset 8 |
| --- | --- | ---: |
| Reader arrived at the return | `0000100001001001` | 0 |
| Guard still intact after three more beats | `0000100011100001` | 1 |

Start with $n$ weighted instructions taking $18n+h$ beats and returning
the trit to 1. Use three copies of that program, a swap to trit 2 and
$32s-(54n+18)$ padding tiles, where $s=\lceil (54n+18)/32\rceil$.
Arrival is at beat $32s+3h$. Sample the new trit at physical tick
$384s+36$ and the same site. For $h=0$ the reader has arrived. For
$h>0$ the guard survives through the sample. This works even when
$h=1$ and arrival coincides with the sample.

The clock has the same first 27 cells on both paths at the return
and after each of the next two beats. Those cells determine the two
boundary bits seen by the adjacent program throughout the 36 ticks.
To prepare that program for the sample, work backward from its desired
bits. A site in the moving frame satisfies

$$
x_i(t)=x_i(t+1)\oplus\bigl(x_{i+1}(t)\lor x_{i+2}(t)\bigr).
$$

Scan from right to left using the two known boundary bits. Repeat for
the prescribed number of ticks. The result depends only on the program
and the schedule. In particular, the inverse does not use the answer.
An arbitrary continuation and its 24-cell guard appear next to the
trit at the sample, exactly where a new reader expects them.

## Count all the way down

There is also a fixed layout for a unary readout. Copy the original
instruction sequence 32 times, finish with one swap and 14 B tiles.
Leave the left of the header blank. The header now emits trits
$1^h0$ on a single orbit, starting at tick $384(18n+1)+36$, spaced
384 ticks apart. For a signed word of length $m$, $n=2m$.

```sh
python3 -m research zero_test countdown ++-
python3 -m research zero_test all -- -
```

Counting from the very first poll instead gives $18n+1+h$ ones
before the zero. That formula works for either sign. Earlier samples
already read 1, and there is no claim about any sample after the final
zero. This distinction matters if a later program wants to act on the
test without being told when to start.

## Check the proof

| File | What Lean checks |
| --- | --- |
| [CountRail](../../../Rule30/CountRail.lean) | The two guard tiles survive every beat up to and including arrival for any trit program. |
| [Countdown](../../../Rule30/Countdown.lean) | The 32-beat clock, the early and late trits, the full sequence and the common intermediate header. |
| [Preload](../../../Rule30/Preload.lean) | The inverse, both blank tails and the same future packets for either answer. |
| [ZeroTest](../../../Rule30/ZeroTest.lean) | The layout, equality without a sign promise, subsequent execution, timed response and unary readout. |

[Replay code](zero_test.py) · [Tests](../../../tests/python/general/test_zero.py) ·
[Open proof goals](../../project/proof_plan/README.md)
