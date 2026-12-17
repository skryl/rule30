# A generated head can take either value at the same read address

The [old elapsed register](../path/README.md) already contained the
whole current queue. [Match](../match/README.md) exhibited two inputs
whose later read times agree despite opposite heads. Here the
phenomenon extends to **any cyclic tag table and any live command
after the initial word has been consumed**, subject to equal current
queue lengths and an arbitrary finite initial mask.

The [same five-phase test](../../../Rule30/PentaShadeUniversal.lean) works
for every two-counter instance, with every choice of that mask,
even an empty one. Its moving reader still calculates an unbounded
date outside Rule 30. It cannot yet arm a single local receiver
for an unknown halt.

## A raw test

Run the two appendants `00` and `01`. The input `10` drains after
four commands and `01` loops. Both reach a generated singleton at
command 3, counting from zero. Initialize each input with every
two-bit mask. No mask is selected by running the program.

| Input | Mask suffix | Choices at commands 2 and 3 | Tick at command 3 | Site | Raw cell |
| --- | --- | --- | ---: | ---: | ---: |
| 10 | 00 | 00 | 131072 | 131033 | 0 |
| 10 | 01 | 01 | 98304 | 98265 | 0 |
| 10 | 10 | 10 | 131072 | 131033 | 0 |
| 10 | 11 | 11 | 98304 | 98265 | 0 |
| 01 | 00 | 01 | 98304 | 98265 | 1 |
| 01 | 01 | 00 | 131072 | 131033 | 1 |
| 01 | 10 | 11 | 98304 | 98265 | 1 |
| 01 | 11 | 10 | 131072 | 131033 | 1 |


## What the installer knows

[The loader](../../../Rule30/PentaShadeLoad.lean) takes a word w and any
finite pad z. Its initial phase supplies the bits of w followed by
z at ranks 3i+1, measured at time zero. It also supplies the last-bit
flags for w at ranks 3i. It never sees an appendant. The
[finite patch](../../../Rule30/PentaShadePatch.lean) has two blank tails.
Its endpoints depend on the combined length and the fixed header.

[Startup](../../../Rule30/PentaShadeBoot.lean) begins at zero. The flags
reveal the input length m. After startup the same [Veil](../veil/README.md)
clock logic runs on a view delayed by 1 + 4(8ᵐ−1)/7 strobes.
The current clock value gives m whenever the reader needs it. This
shift makes Veil's mask at every rank the actual bit there at time
zero. Even after z ends, further masks are supplied by the orbit.

## What a date discloses

At command k ≥ m with nonempty queue v, let y be the contiguous
section of z starting at k−m with length |v|. Suppose z covers
this section. Write B for the octal integer whose successive
low-to-high digits are 6 where v and y agree and 4 where they
differ. The [first physical head read](../../../Rule30/PentaShadeExact.lean)
occurs at the following strobe and moving site, with P ordinary
ticks per strobe.

```text
r = 8^k (B + 2)
t = P r
x = t + tap(3k + 1)
```

Every pattern of |v| such digits occurs for exactly one choice
of the active pad y. Therefore a uniform independent pad makes
the distribution of this absolute read address depend only on
the command number and current queue length. The proof is a
bijection on finite words. It assumes no randomness in Rule 30.


[notByTime](../../../Rule30/PentaShadeCoincide.lean) rules out **any**
function of k and r that predicts both heads over all pads when
two such runs reach opposite heads and equal queue lengths.
This result concerns the current address. The full history of
observations, the chosen pad or changes in the lengths of
successive queues can still distinguish the runs.

## Repeating the read

With a fixed maximum write length a, reserve two
[repeat slots](../../../Rule30/PentaShadeCalendar.lean) for each k.

```text
r₀ = 4 × 8^((3+a)k)
r₁ = r₀ + 2 × 8^k
choice = floor(r / (2 × 8^k)) mod 2
```

They come after the true read for k ≥ m. At the same moving
rank the chosen slot supplies the actual head and the other
supplies its complement. The slot choices for any finite live
block starting at m run through every binary sequence exactly
once as the corresponding pad varies. [Involution](../../../Rule30/PentaShadePad.lean)
proves this for arbitrary tables. [Service](../../../Rule30/PentaShadeService.lean)
applies it to Pulse and proves that any unbounded set of allowed
report numbers suffices, provided the earlier computations and
mask reads continue. Skipping all that arithmetic remains open.

```sh
lake build Rule30.PentaShadeCoincide
make orbit_fast
python -m research penta_shade
python -m unittest discover -s tests -p test_penta_shade.py -v
```

The independent native replay checks every flag, head and write mask
in the table. The two large repeat dates are checked on smaller
one-appendant programs.
