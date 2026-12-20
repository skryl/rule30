# Growing spatial periods and programmable scans

One isolated live cell produces finite windows with every least spatial
period `3·2^k` at explicitly retimed samples. At each doubling, changing
one earlier result can switch the phase across the entire remaining
window. More generally, **any finite list of finite OR/XOR scans can
be prepared on one finite row**. Every input and intermediate answer
is read at a specified raw cell. After the last scan, the same orbit
still displays unbounded spatial periods.

A second construction adds two unsigned integers of arbitrary equal
width. The low sum bits replace earlier writes on the original rays
and the overflow chooses when the growing periodic region starts.
A change to the overflow remains observable at every later sample.

The operations, operands and list length are chosen before the first
tick. The list construction places new programs on fresh rays. It
does not implement a loop that chooses its next program from its own
previous outputs.

[Two linked scans](LINK.md) give a finite program with a nonlinear
operand at each address. A separate intervention test changes any
subset of the operands and verifies the results of every later gate.
[Delayed arrivals](RELEASE.md) reuse the same generated bits in later
visits and support a separate array of isolated registers.

## Reading ordinary forward ticks

Index rays by natural numbers `i`. Ray `i` at tick `t` is physical
site `t-i`. The initial row is blank on all sites strictly to the
right of zero. In this moving frame a forward step is

    H(x)[i] = x[i] XOR (x[i-1] OR x[i-2])

where missing bits are zero. Define a scan from low to high indices,
starting in the cold state. Each entry gives the new state. Emit one
if and only if that state is hot.

| Entering state | Read 0 | Read 1 |
| --- | --- | --- |
| Cold | Cold | Hot |
| Warm | Hot | Cold |
| Hot | Hot | Warm |

This scan is the two-sided inverse of H on these tapes. Each prefix
of length `d` returns after `2^d` ordinary ticks by the triangular
prefix theorem. Thus the first `d` rays at date `2^d-r`, for `r ≤ d`,
are exactly the result of `r` scans of the initial tape. Increasing
the width strictly from one sample to the next makes all sample
dates strictly increasing. The time difference performs one scan on
the old prefix for **any** value of that prefix.

The uniform schedule in Lean uses
`capacity(d,r) = (d+3)·3^r·(r+1)`, with `d` the initial tail bound.
Sample `r` is at `2^capacity(d,r)-r`. This deliberately loose bound
gives room for the programs below. The examples use smaller sufficient
windows. The dates become very large. Except in the small direct
tests the Python code computes the equivalent scan.

## Where the growing periods come from

Call a tape a starter if it is eventually zero and its first scan is
eventually one. The isolated live cell at ray zero is a starter. Its
first two scans are all ones and `100` repeated.

After the second scan, every starter has least tail period three.
No later tail is all ones, and no two scans have identical eventual
tails. To see the latter, push two equal tails forward by the smaller
of their depths. That would give a positive scan depth with an
eventually zero tail, contradicting the all-one first scan because
forward steps preserve an eventually zero tail.

A periodic tail containing a zero can be read in blocks ending at a
zero. After such a block there are at most two possible scan states.
The eventual period therefore stays the same or doubles. Pushing
forward recovers the old tape, so the old least period divides the
new period. If the same period `p` persisted for more than `2^p`
scans, two aligned periodic words would coincide. This proves
unbounded growth. `Setup.stages` verifies least periods in finite
physical windows by checking a full revolution against every smaller
positive shift. A finite seed at a finite time still has finite
support in the original physical row.

For the isolated cell, the first changes after the all-one sample are

| Scan count | 2 | 4 | 10 | 18 | 66 |
| --- | --- | --- | --- | --- | --- |
| Least period | 3 | 6 | 12 | 24 | 48 |

## Switching and programming

When `p` doubles, two incoming scan states a distance `p` apart
can never agree in the old periodic region. If they agreed once,
their outputs would agree forever. Consequently every old zero
produces opposite outputs in the two phases. There is a zero that
becomes zero in the base phase. Changing just that input to one
selects the other phase at *every* later site. `Setup.routes`
proves the effect on the actual tick interval and also identifies
the unedited readings at both phases.

The same disagreement forces a pair of old bits `10` at which the
two incoming states are warm and hot. This pair recurs every `2p`
rays. Its second site emits the updated state bit.

| Input pair | Action on the state bit |
| --- | --- |
| 10 | Keep |
| 00 | Set to one |
| 11 | Invert |

Using the first site for the complemented operand gives OR. Using the
second site for the operand gives XOR. The initial bit is zero and the
prefix results are literal bits at the second sites. A keep instruction
between two selected pairs needs no change to the original tape.

To compile a program at depth `r`, write the pairs into the modeled
scan at depth `r`, then push that tape forward by `r` ordinary steps
to obtain the *initial* row. An instruction at `i` can only change
initial rays `i` through `i+1+2r`. Using spacing
`2p·(floor(r/p)+1)` makes these blocks disjoint. Each block depends
only on its own instruction. `Setup.blocks` proves this independence
and `Setup.physical` proves the physical input and output readings.
All keep instructions recover the original row.

A finite patch leaves the starter condition intact with a larger
tail bound. To insert another program, choose a sufficiently late
doubling and start the new patch beyond all earlier sites. All earlier
rays keep their full histories by one-way dependence. Induction gives
`series`, the one-row theorem for a finite list of arbitrary programs.

## Arithmetic and reuse

Write the following seed from the right boundary toward the left.
Here `!` is Boolean complement. Each group uses one digit from each
number, least significant digits first.

    !carryIn   (!a !a b !a b b)*   110111111   000...

For width `n`, read at `2^(6n+10)-1`. Ray `6k+3` now holds sum bit
`k`, overwriting one of the copies of `b`. The last site of its group
holds the complemented output carry. Ray `6n+3` holds the overflow.
`Add.addition` proves the full integer equation. The original
encoding uses three copies of each operand bit.

Start instead from H of this seed. The first and second samples then
write the operand and the sum to the same ray. `Add.reused` gives the
starting bit, earlier write and later sum. `Add.loaded_sum` proves
the resulting arithmetic equation. In the separate logic mode with
`a=1`, `b=0`, replace only the middle copy at each mark by its own
independent operand. With initial carry one, the output is NOR of all
these earlier writes. `Add.feedback` proves the effect of substituting
just one of them inside the physical waiting interval.

Overflow one produces an all-one tail immediately at the arithmetic
scan. Overflow zero produces an all-zero tail there, then an all-one
tail one scan later. Both start unbounded growth. At the sample `r`
scans after the sum, any two loaded computations with different
overflows differ somewhere in *every* interval of `2r+1` rays entirely
inside the measured tail. Otherwise `r` forward steps would recover
the same overflow there. This is `Add.dense`.

## Reproduce

    python -m research ring_scan --passes 70
    python -m research ring_scan --program XPSXP
    python -m research ring_scan --add 0101 0011 --carry 1
    python -m research ring_scan --add 1 1 --direct
    python -m unittest discover -s tests -p test_ring_scan.py -v

The program letters stand for invert, keep and set (`X`, `P`, `S`).
The example emits `11100` on rays 3, 15, 27, 39 and 51. The one-bit
direct addition runs all 65,535 ticks. Import `Rule30.Ring` for the
proofs in the `Rule30.RingScan` namespace.
