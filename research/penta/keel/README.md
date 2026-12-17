# All commands and writes on one ray after startup

[Keel.fixed](../../../Rule30/PentaKeelPatch.lean) detects tape exhaustion in
the [fixed universal five-rule tag system](../overview/README.md). The installation
is a finite Rule 30 patch with blank exteriors. The same observation
rule starts at strobe zero for every input. Each live visit samples a
single ordinary Rule 30 cell and advances to a later strobe.

**Every visit respects the Rule 30 speed limit**, including during
startup. Once loading has finished, every command and every single
write uses the same right-moving ray. It travels at speed +1. The
choice of ray depends only on the input length.

**The observer still carries the masked queue in its date.** It
performs unbounded arithmetic and chooses when to sample. The leading
bits of the date report exhaustion. This supplies neither an
autonomous Rule 30 alarm nor a stationary observation.

## A shared date at which the cell matters

Use the two rules 00,01 on inputs 10 and 01. The former empties after
four commands. The latter repeats its entire configuration after two.
Both have 62 startup readings, then use ray −27. Here are visits
counted from zero. The phase shown is the strobe modulo 64.

| Visit | 10 | Phase | Bit | 01 | Phase | Bit |
|---|---|---:|---:|---|---:|---:|
| 62 | head 0 | 32 | 1 | head 0 | 32 | 0 |
| 63 | mask 2 | 1 | 1 | head 1 | 0 | 1 |
| 64 | mask 3 | 2 | 0 | mask 2 | 1 | 0 |
| 65 | head 1 | 0 | 0 | mask 3 | 2 | 1 |
| 66 | head 2 | 33 | 0 | head 2 | 1 | 0 |
| **67** | **head 3** | **2** | **0** | **head 3** | **2** | **1** |

[Match.shared and Match.literal](../../../Rule30/PentaKeelMatch.lean) prove
equality of the **entire date and site** at visit 67. The remaining
masked queue is one zero in each case. The physical bits are opposite,
and only the first run reports exhaustion at visit 68. There is no
function of the date alone that chooses the next appointment for both
jobs. Their previous traces differ.

## Single westward startup pass

Write m for input length. The loader sets two phases per input bit
using the [panel](../../../Rule30/PentaKeelLoad.lean) with header 101 and
period 32. Even ranks 2i below 2m have a one. Odd ranks 2i+1 carry
the input bit XOR the last input bit, using zero for an empty word.
Rank 2m holds a zero. The final rank r = 2m+1 carries the common
mask. All those bits are fixed by calibrating the seed one rank
at a time. Changing the seed by 2^j flips rank j and preserves all
earlier ranks. The resulting patch lies between
−2(32 · 2^(2m+2) + 1) and 2 inclusive.

The loader uses tap positions. The observer needs no position table,
length, or list of commands from the loader. It locates each rank by
[Sail's first mismatch](../sail/README.md). Start at ray −2. To find
rank a, compare two readings with phases 0 and 2^a modulo 2^(a+1).
When they agree, move one ray west and try again. At a mismatch, use
the first reading and begin the next search **on the same ray**.
Ranks lie in strictly westward order. The whole pass therefore takes
[exactly 2(D+r+1) visits](../../../Rule30/PentaKeelBoot.lean), where
D is the final tap's distance from −2.

## The service ray

For every visit after that pass, the ordinary spacetime coordinate is

    tick = 32u
    site = 32u − 2 − D

where u is the strobe date. The same physical ray serves every pop
and every mask. Let H = 2^r. Its value after H strobes is always
the complement of its current bit. Thus it has exact period 2H.

The logical slot index i starts at zero. Each pop consumes the
next slot, and each append creates a fresh slot at the tail. The
mask for slot i is the service ray at phase

    tᵢ = max(0, i+1−m) mod 2H.

Every initial slot therefore uses the same mask. For every newly
produced datum d, query its slot phase, observe the mask M, and
append d XOR M to the date's queue. Future masks complement at
interval H and repeat at 2H. On popping a slot with masked bit c,
sample at phase tᵢ + Hc modulo 2H. That raw sample equals the actual
logical head. [Keel.returnBit](../../../Rule30/PentaKeelSlot.lean) pairs
each write with its later physical return and proves strict time
order. Between these contacts the date holds the record. The Rule 30
row evolves without intervention.

## Date arithmetic and verification

[Seven equal-width binary fields](../../../Rule30/PentaKeelDate.lean) encode,
from low to high, phase, distance from −2, rank, masked tape,
operation, index and pending length. A leading 10 denotes a live
visit and 11 completion. The initial date zero starts the scan.
At each step choose a field width at least one greater than before,
large enough for all new fields and at least rank plus one. Upper
fields leave the required physical phase unchanged. For appendants
of length at most two, [Keel.rate](../../../Rule30/PentaKeelWidth.lean) proves
width i+1 at live visits i > 0. Date arithmetic can be very large
even for tiny examples.

    lake build Rule30.PentaKeelMatch
    python3 -m research penta_keel --dates
    python3 -m unittest discover -s tests -p 'test_penta_keel.py'

The replay finds exact return periods by evolving complete clipped
suffixes. It compares both outcomes with a separate tag interpreter
and checks the speed limit, mask phases and returned data. One test
disables tap lookup after installation. Another checks 140 generated
mask readings on the looping example. Large ordinary dates are
evaluated by period reduction.
