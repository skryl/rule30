# Duplex · a real high decoy and a later physical rejection

On the nonregular Tide promise, one raw Queue cell and a sequence
of two-cell comparisons jointly control the oscillator at **site 2**.
The detector needs no date. It looks for the first missing high of
`01111011111`, or equivalently the first stationary `0011` on
sites −2 through 1 one tick later. Every unmarked input keeps the
exact rhythm forever, including inputs that produce a genuine high
at the inspected Queue cell.

At a fixed input length there can be arbitrarily many choices for
which later comparison must catch that high. For each choice a
different live unmarked input exposes that comparison uniquely.
Flipping either physical operand just then causes an alarm. Flipping
a single operand at any other trial leaves the oscillator intact.
On a marked input, flipping either operand at **any** trial, or
flipping the actual generated marked cell alone, restores the
unbroken rhythm forever.

## The ordinary Rule 30 comparison

Put a register bit r at site m. Its eastern continuation is free.
The 18 cells at m−18 through m−1, least significant site first, pack to

    0x467 + 2048*a + 4096*b.

Thus a is at m−7 and b is at m−6. After nine ordinary Rule 30 ticks,
the bit **at the former site of a** is r AND (a = b). The next two
cells west of it are zero. Every cell strictly west of the new register
is independent of the current controls and the entire upper row.
The proof uses a 3-bit output check for all eight upper triples
and a second check for every 7-bit lower context.

Any finite list of pairs can be presented with no changes after
installation. To add a comparison in front of an existing panel, use
the left-permutive Rule 30 inverse to restore that panel below the
two forced zeros after nine ticks. Use the plate for (0,0) during
the inverse. Insert the actual two operands afterwards. This works
because both operands have the same protected western output for
all control choices. At an arbitrary later trial, complementing one
operand gives exactly the entire current row of the corresponding
companion execution.

The first operand and the resulting register are vertical, nine
ticks apart. Successive trials move seven cells west. The final
oscillator is stationary throughout. For arbitrary equal-length
operand streams the physical result is their equality conjoined
with the initial register. The simpler Tide installation supplies
the same flags on both streams. The stronger construction below
draws the streams from disjoint portions of the actual input.

## What the later checks decide

Use a neutral prefix of p frames with flags xs, then one of the two
Tide bodies. Write k = n+1. Each frame has 14 bits. U, D and E have
a single high at offsets 7, 1 and 10 respectively.

| Body | Generated mark | b |
|---|---|---|
| U^(3k) D U^k E | Yes | 1 |
| U^(2k) D U^(2k) E | No, with unbounded further writes | 0 |

The first neutral flag c defaults to zero on the empty prefix.
Let s be the number of high flags **after** that first flag.
Two clock alignments depending only on p, n and c give the
following truth table at the selected time t.

| b | c | Raw tap at t | Every pair matches | Missing high |
|---|---|---|---|---|
| 0 | 0 | 0 | Yes | No |
| 0 | 1 | 1 | No | No |
| 1 | 0 | 1 | Yes | Yes |
| 1 | 1 | 1 | Yes | Yes |

In the first row, changing only the low raw tap makes the alarm
fire. In the second row even a high tap has no nonempty parsed
tape at that date. In the last two rows the tap is part of the
actual first marked parse. The raw moves through that mark, and all
raw moves on negatives, obey the original, loaded SparseTag program.

Strip the neutral frames. Take 14n+7 bits from offset zero and
14n+7 bits from offset 14(k+c). Both windows fit and are disjoint.
Prefix each with s low bits and pad the rest with zeros. Feed their
corresponding bits as the successive operands. Until zero-based
index i = s+14n+1 all pairs match. At i the pair is (0,1) exactly
on the second row of the table. Every subsequent pair matches.

For any p greater than zero, take the first flag high, then choose
s among 0 through p−1. This gives p different essential comparison
indices at the same total input length, program, clock period,
initial moving ray, receiver location and potential alarm date.
The intermediate contact times can differ. Within any one choice
of flags and n the two bodies have exactly the same contact date,
trial count and trial positions.

## Timing and preparation cost

For capacity B use K = Duel.budget(B)+B+2 and T = 9K+1.
The Queue period is 2^28. The raw tap travels on the ray
q = pin(T)+7K+1, with pin(T) = 159+104T. At t it is at q+t.
After K−t comparisons and a final 8t+1 ticks over a clear strip,
the value is at pin(T) at tick T.

    t + 9(K−t) + 8t+1 = T
    q+t − 7(K−t) − (8t+1) = pin(T)

The first possible loss is at 209T+314. Every input in this
capacity uses the same finite interval starting at 9 on the same
period-143 western ether. In fact the histories coincide at sites
below 142+72T+32v for all v through T. The automatic version takes
B equal to the raw input length.

**Installation does substantial work.** It recovers the neutral
flags and remaining length, computes the raw launch rank, and
derives t from the known positive rank formula for this promise.
Both clock phases can be chosen in advance for each p and n.
Their preparation uses a clock alignment search and a probe of a
reference trajectory for the high-decoy phase. The data paths use
the original raw clock and the two literal windows. Neither a
window comparison nor a search for D is used to form the controls.
The inverse steering encodes each remaining comparison into an
initial row, then steers the moving contact and the western key.
It can take an enormous finite amount of work. The initial cells
near these apertures can depend on the full source. Only the
western region specified above is guaranteed common.

This proves intrinsic detection on the Tide promise with a
prepared raw contact and an unbounded family of later physical
checks. The later operands are prepared copies of input bits.
They do not constitute additional moving Queue commands. General
detection of a first unknown marked command remains open.

## Reproduction

Import `Rule30.WatchHeadCanalDuplexVerified`. Under
`Rule30.SparseTag.Tide.Duplex.Challenge` use

* `works`, `advancing`, `uniform`, `common` for the loaded physical clock,
  simulator relation, raw reports and common geometry.
* `prior`, `verdict`, `decoy`, `selective`, `cohort` for the first
  possible disagreement and every single-operand intervention.
* `generatedFirst`, `veto`, `continuing`, `unbounded`, `inseparable`
  for genuine generation, persistent negatives and unrestricted sizes.

The general physical list operator is in `Rule30.Cable.Duplex`.
See `Ready.value`, `western`, `advance`, `vertical`, `splice`,
`changedResponse`, `result` and `exact`.

    python -m research watch_head_canal_duplex
    python -m unittest test_watch_head_canal_duplex.py

The small replay uses a toy upper word, actual raw window prefixes
and the literal stationary oscillator. With K=4, t=1 and q=4036,
the register histories are 1111, 1100 and 1110. The first gives
loss at 8047 and alarm at 8048. The others stay cold through the
finite scan. Their unique rescuing trials are 1 and 2 respectively.
The actual full-scale raw Queue coupling and infinite-time claims
are proved in Lean.
