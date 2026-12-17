# Adding a countdown to a register

[Add two to seven](https://rule30.computer/#circuits?demo=programs&mode=add&word=%2B%2B&state=7)

Write a short block of data on the left of the [countdown](../zero/README.md).
Initialize it to `m`. On the right, give the countdown a word with
nonnegative total `h`. As the timer counts down, the register counts
up. At the first scheduled zero the register holds `m+h` modulo `2^n`.

The precision `n` is arbitrary. Both backgrounds may be blank.
The signed data and the initial register are encoded independently.

```sh
python3 -m research accumulator --bits 3 --initial 7 ++
```

| Tick | More units? | Three physical bits | Decoded phase |
| ---: | ---: | :---: | ---: |
| 30,756 | 1 | 010 | 7 |
| 31,140 | 1 | 111 | 0 |
| 31,524 | 0 | 001 | 1 |

The example advances two steps and wraps around once. With four bits the same sum fits and
the result is nine. Run `python3 -m research accumulator --bits 4 --initial 7 ++`.

## What to read

At tick `t` read the standard 16-cell trit starting at site `t`. A one
means another unit remains. A zero marks the answer. The first six register
taps are at distances 3, 6, 7, 9, 12 and 13 to its left. For three bits,
read `t−3`, `t−6` and `t−7`. Each tap can depend on lower digits
in the phase code. The physical bit string therefore needs decoding.

The clock runs every 384 ticks. With `L` signs, let `s` be `36L+1`
rounded up to a multiple of `2^n`. The compiler pads the countdown with
`32(s−36L−1)` extra tiles. This depends only on precision and input length.
At every scheduled tick `384(s+k)+36` for `0 ≤ k ≤ h` we have

* the physical trit is 1 for `k < h` and 0 for `k = h`,
* the decoded phase is `(m+k) mod 2^n`.

The first of those ticks is the start of the requested countdown.
Reaching zero changes the trit, but the register still receives the
usual clock signal through this last sample. Later ticks have no guarantee.

## Why there are enough digits

Measure sites just to the left of the moving header, nearest first.
After one tick each site is its old value XOR a function of the sites
closer to the header and the two border bits. The nearest difference
between two strips given the same border bits survives at exactly the
same distance. This property also holds over a whole clock period.

Start from a blank strip and let the header run. Its leftmost one
moves two sites farther into the strip per tick in these coordinates.
After `2^i` periods there is a one at distance `768 × 2^i`. Choose
the **nearest** one at that phase as tap `i`. Compare phase zero and
phase `2^i` after any equal number of periods, then again 36 ticks later.
They still agree through all sites closer than tap `i` and disagree at
the tap. Doubling the shift flips that tap twice, so the next tap must
be farther away. This gives a decoder one digit at a time.

For `n ≥ 1`, at most `768 × 2^(n−1)` sites suffice. Initializing only
through the last tap works because more distant sites cannot affect
these readings. The Python implementation finds the taps by doubling
a trial width and builds a table of all `2^n` phases. It then samples
a single ordinary Rule 30 evolution. The formal decoder only needs the
chosen bits, and its proof has no upper bound on `n`.

## What still needs a computer to do it

Here the register advances with time. The data chooses **when** the
stop trit appears. The observer decodes the register at that tick.
This does not yet freeze the sum for later use, or feed all its bits
into an autonomous repeating program. The number of bits was selected
before the run.

## Proofs

* [Arithmetic.lean](../../../Rule30/Arithmetic.lean) connects the strip update to
  physical Rule 30 and proves its triangular form. Its `no_odd_multiplier`
  also rules out a specific implementation of serial arithmetic. A fixed
  strip fed by two fixed boundary words, one per binary digit, cannot
  implement arbitrary-length least-significant-bit-first multiplication
  by an odd constant greater than one with a fixed additive constant.
* [Odometer.lean](../../../Rule30/Odometer.lean) proves the toggle, order and
  recovery properties for general triangular maps.
* [Accumulator.lean](../../../Rule30/Accumulator.lean) constructs the actual taps,
  the finite seed, and the schedule. `transfer` applies to any certified
  weighted program of nonnegative final delay. `add` gives exact addition
  for signed words when the result fits.

```sh
lake build Rule30.Accumulator
python3 -m unittest tests.python.general.test_accumulator
```
