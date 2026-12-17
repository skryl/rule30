# One remote bit controls two decisions on a recurring clock

Load any two-input truth table g. Put raw bits a and b at sites
934+15n and 936+15n, with n any nonnegative integer. Each bit can be
changed without editing another cell.

At tick D = 4260+70n, a twenty-tick loop starts at a fixed position.
The first two primary NANDs compute g(a,b) and its complement.
Exactly one of their two optional NANDs runs. The answer determines
which one. All subsequent cycles use the same physical detectors,
and every two consecutive cycles include at least one optional NAND.

| Tick | Event |
| ---: | --- |
| D+1 | First primary NAND reads sites 3 and 4 |
| D+7 | Site 2 holds the answer r = g(a,b) |
| D+8 | Sites 1 and 2 both hold r |
| D+9 | Optional NAND runs if r = 1 |
| D+21 | Next primary NAND reads sites 3 and 4 and computes ¬r |
| D+28 | Sites 1 and 2 both hold ¬r |
| D+29 | Optional NAND runs if r = 0 |
| D+41 | The next primary NAND runs on both paths |

One comparison tests the dependence of **both decisions on site 2**.
On a separate copy of the row at D+7, replace just site 2 with v.
The first optional NAND now runs if v = 1. The next primary NAND
computes ¬v. The second optional NAND runs if v = 0. Both copies keep
the recurring loop for all future time. The ordinary run requires
no intervention.

## What repeats

Take T = D+20k for any k ≥ 0. A sixteen-cell word at sites −14
through 1 reports at T+1. A second word at the same sites reports
at T+9 just when the first NAND result is high. There are no other
reports, including during startup. Exactly one of six finite patterns
identifies a time when site 2 holds the primary answer **before it
splits into copies**. Its time is T+4, T+5 or T+7. Replacing site 2 at
that marked time selects whether the optional NAND runs at T+9,
and the next primary NAND runs at T+21 for either choice.

The special dependence of the following primary result on this
replacement is proved for k = 0. For the later cycles the replacement
theorem guarantees control over the current optional instruction
and reentry into the same infinite loop.

The optional NAND reads sites 3 and 4 at T+9. Its result is at site 2
at T+15, then at site 2 beside its complement at site 1 at T+16.
Every pair of consecutive cycles contains an optional instruction
because two consecutive primary NANDs cannot both answer zero.
The proof covers all right words satisfying the entry condition.
It does not assert that zero primary results recur infinitely often.

The detector words below read from smaller sites to larger sites.
Concatenate the two columns of bits. Each listed payload gives
one complete pattern.

| Phase | Sites −14 through 0 | Payload starting at site 1 |
| ---: | --- | --- |
| 1 | 100000100010101 | 0 |
| 9 | 000000101010101 | 0 |
| 4 | 101010101111101 | 111100, 111010, 111011 |
| 5 | 001010101000001 | 011 |
| 7 | 010010101010110 | 000, 010 |

## Construction and verification

Use the same transmitter as in [the remote gate](../jump/README.md),
leaving twelve extra cells of its tile before the arbitrary suffix.
The suffix starts at site 4280+70n. Its final one serves as a length
marker. Every cycle retains the whole input. The physical right half
at tick D+20k distinguishes all strings, and the rightmost set cell
is at site 8540+140n+length(suffix)+20k.

The initial boundary requests of the remote gate run for 4242+70n
ticks. Then apply eighteen requests, reading low bit first. In the
positive case the site-zero word is 0x3269 and the masked site-one
word is 0x3db09. In the negative case use 0x415d and 0x37e41.
These requests determine the initial left half by the same inverse
Rule 30 calculation. They are installed at initialization.

The terminal controller uses an eight-tick pass followed by a
twelve-tick pass. Its site-zero clock has low ticks only at phases
7 and 19. In the final long run of high ticks the two neighboring
sites settle to 01, by the nine-tick result in Plan.Pinned. When
the next cycle begins the two sites both hold 1. The temporal
columns at sites 0 and 1 are initialized for the leftward recurrence
with the pair (0x7ff7f,0). Each successive pair is

    (rotateRight20(c,1) XOR (c OR d), c).

The phase-zero rail agrees with the period-155 tail of the shorter
controller after an offset of 1679 cells. In the full initial row
the fixed left tail begins by site −(67709+1085n). The right tail is
zero. Neither varies with the operands, program, distance or suffix.

Import Rule30.QuickTwentyMemory. In Rule30.Quick.Seven.Repeater,
raw, encoded, controlled, Programmed.first, Programmed.instructions,
Programmed.data, Programmed.frequent, extent and recover give the
claims. The fields of Switch and Route give the single-cell test
through the second decision. In Rule30.Quick.Twenty, decision,
follows, recurring and Runs.marked give the loop independently
of the transmitter. The seven-cell coverage calculation in
QuickTwentyReturn rules out consecutive low results even with a
fresh unrestricted eighth cell on every tick.

Run the independent light-cone replay with

    python3 -m research quick_twenty --block 17 --suffix 0xf00d27abc --passes 64

It uses quick_jump.py for the transmitter constants and the bytewise
inverse. It checks all 64 assignments, 4096 primary NANDs, every
optional NAND and 8192 one-site tests. The Lean theorems quantify
over all times and input lengths.

This supplies a programmed pair of dependent decisions followed by
unbounded recurring choices. It leaves the problem of programming
an unbounded sequence of such decisions from finite input open.
