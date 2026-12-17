# Two stock edits and a westbound response

Two individual flips on the period-101 stock compute **NAND** after
an arbitrarily long flight. There is no left program for this experiment.
A different, ten-cell pulse yields an exact westward response over an
arbitrarily long interval. Its guaranteed return distance grows only
logarithmically with the initial separation.

```sh
lake build Rule30.DoubleTapeStridePair
python -m unittest tests.python.double_tape.test_double_tape_stride
python -m research double_tape_stride 4
```

## Two one-cell inputs

Number initial sites by j. The stock bit at physical site j+t after t
ticks is bit (95+j+11t) mod 101 of 863665196630573900275863889223,
counting from the least significant bit. Choose any natural n. Let
T = 1010n and place the two input switches as follows.

* Input p flips site −7.
* Input q flips site −2+909n. The changed cell heads east one site
  every ten ticks in its local marker pattern.

Use all four input combinations. Through tick T+3 the XOR of the four
physical outputs vanishes at **every** site. At T+4 it first becomes
nonzero, including at site T−4. Two ticks later this very site reads
NAND. When n is a multiple of four there is another copy, followed
by a guard bit equal to one, two ticks later.

| p | q | T+4 at T−4 | T+6 at T−4 | T+8 at T−6 and T−5, 4 divides n |
|---|---|---|---|---|
| 0 | 0 | 1 | 1 | 11 |
| 0 | 1 | 1 | 1 | 11 |
| 1 | 0 | 0 | 1 | 11 |
| 1 | 1 | 1 | 0 | 01 |

The sample n = 4 uses inputs at −7 and 3634. The Python replay checks
the first interaction at tick 4044 and site 4036 by running all four
cones, then reads the gate at tick 4046 and the guarded copy at 4048.
The [Lean proof](../../../Rule30/DoubleTapeStridePair.lean) allows arbitrary
material beyond the marker's guard in the q = 1 case.

## A response traveling west

Replace the p edit by flipping −16, −14, −11, −9 and −7 together. This
is XOR 677 on ten sites starting at −16. Keep the same one-cell q input.
For n divisible by four, sites T−7 and T−4 simultaneously give AND and
NAND at T+7 ([proof](../../../Rule30/DoubleTapeStrideLogic.lean)).

For any desired number K of further steps, choose n to be a positive
multiple of 2^(430+47K). The first 430+47K rays below −6 return to
their initial values at the encounter. The upper marker enters the
same position as it would have at n = 0. No cell is changed at T.

For every k from 0 through K, read 25 sites beginning at T−75−6k at
tick T+361+41k.

| Inputs | Word, west to east |
|---|---|
| Neither, marker only or both | 1010101110001010100101101 |
| Pulse only | 1011110010001000110011001 |

Thus the arriving marker cancels a westbound head. The four-run XOR
records that cancellation as a traveling nonlinear response. The
result with both inputs is ordinary stock at these sites. It does not
send a freestanding perturbation through untouched stock. The encounter
also puts the east marker on a different track. At T+42+10k the first
departure on that local track is at T−18+k whenever 57+9k restored
rays are available.

The [finite contact checks](../../../Rule30/DoubleTapeStrideContact.lean) use
42 and 361 ticks. [The crossing proof](../../../Rule30/DoubleTapeStrideCross.lean)
applies exact recurrence and excludes interference from the distant
marker. [The echo theorem](../../../Rule30/DoubleTapeStrideEcho.lean) proves
the whole family. Python directly replays the local post-contact
experiment at n = 0. The very large remote times rely on the proof.

## What a single restored marker can do

[Stride](../../../Rule30/DoubleTapeStride.lean) places an eastbound head at
96+101c. Site 99 is one precisely when c is positive. Site 100 is
always one. An arbitrary lower continuation can be installed without
knowing c or the upper tail. [Three passive shifts](../../../Rule30/DoubleTapeStrideShift.lean)
have the same physical displacement of 120 sites.

| Command | Ticks | Rays consumed | Domain |
|---|---:|---:|---|
| + | 2210 | 2090 | All c |
| = | 1200 | 1080 | All c |
| − | 190 | 70 | Positive c |

The different durations matter. For example, +− and == have the same
aggregate action and can have identical initial material. These
operations alone give no dynamic choice of duration.

[The rigidity theorem](../../../Rule30/DoubleTapeStrideRigid.lean) concerns a
fixed duration t, fixed nonnegative ray shift w and common lower
controller. Require a valid head at the exit and restored stock on
the *entire* lower half-line. Let f be the output count for each input
c ≥ m, with unbounded image. The upper continuation may even depend
on c. Then the lower controller is stock, t = 10k, and

```text
w + 101m = 9k + 101 f(m)
f(c) + m = c + f(m).
```

Consequently a total such operation cannot implement saturating
subtraction. The result leaves open representations with additional
heads, modified lower outputs, bounded images or variable duration.
The collision and shifts do not yet implement the recurrent growing
distance and live choice of return speeds needed for two counters.
