# Borrow

The same fixed marked table and unpadded input language as Grid now
have an implementation in which the source's intermediate generated
heads are sampled in the Rule 30 orbit. Any finite binary string can
occur in order at these samples before the test. Individually clearing
the one sampled site in a second orbit has a precise effect on the
stationary detector.

Import `Rule30.CompassBellCrestBorrowStream`. The main namespace is
`Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow`.

## Source commands

Input parameters are a height h and two independent tallies
0 ≤ m < 2^h and 0 ≤ n ≤ 2^h. The fixed 36-phase table, literal
binary encoding and negative infinite Thue–Morse tail are Grid's.
Phase 15 is marked. At the beginning of pass i the surviving U and
D counts are

    u = floor(m / 2^i)
    d + c = floor(n / 2^i) + c

where c is a bit. Initially c = 0. The next value is 1 if u is
even and d odd, 0 if u is odd and d even, and unchanged for equal
parity. The literal command reached after the pass's clock prefix,
u copies of U, d copies of D and a three-bit offset has head c.
For i < h this is phase 3 or 21, hence unmarked. The theorem
`reads` is about the ordinary binary CTS transition, including
the bits consumed while the next tape is already being constructed.

Write S(i) = 2 (3^(h−i) + 2·2^h + 2^i) and let J(i) be the sum
of S(k) for 0 ≤ k < i. The sampled command number is

    j = 18·J(i) + 12·3^(h−i) + 18·(u+d) + 3.

The final marked-phase candidate is at F = 18·J(h) + 15. It is the
first true mark when m < n. Otherwise all commands are live forever
and the queue grows without bound.

## Installation and timing

The code reads h, m and n from disjoint projections of the source.
It installs one HiddenTile.Buffer chain. Each group has S(i)−1
propagate commands followed by a single digit operation selected
from bit i of each input tally. A final digit operation handles
n = 2^h. No installation step propagates the carry, evaluates the
comparison, runs a source command or waits for feedback.
The physical detector is the fixed 193 cells −194 through −2 of
`HiddenTile.Register.detector`. It matches exactly at

    T = 351 + 62914·L,    L = J(h) + 1

on positive inputs, and never otherwise (`exact`). Both tails are
fixed. The patch length is 1669 + 260927·L + 2·|input| + 2.
The extra eastern data are a passive history tag. They ensure that
the entire source word and elapsed time are determined by every
future row (`history`). Its construction evolves only an isolated
self-delimiting record up to the selected right boundary.
`HiddenTile.Buffer.tagged` proves the machine works for this suffix
because its operating conditions end strictly before the record.

The command correspondence uses no observations or operand values.
Before F the clock is 830·floor(j/18) plus 260r for r = j mod 18
below 3 and 782 + 3(r−3) otherwise. At F it waits for T−1.
On infinite negative runs it then advances one tick per command.
This long final wait accommodates transport to the fixed detector.
Theorems `init`, `functional` and `nextSignal` give a single-valued
positive-duration simulation of every command through first mark.
At every visit to phase 15, `head` computes the head from a fixed
finite window by testing the 193 next-cell values. At F the head
is literally cell −1. Forcing that one cell to either bit forces the
detector to the corresponding value one tick later (`controls`).

## Earlier physical causes

On every pass i < h the command above samples one site

    x = 10·(913·L + 5) − 9 + 141·(L − floor(j/18)) − 119.

`sampled` shows its equality with the actual tape head. `travel`
proves the samples are strictly later and farther west. Their
addresses and the observer's choice of a sample do not trigger
anything in the machine. `original` proves the remaining run
reports at T exactly for u < d + c. `altered` proves that clearing
this single site and running ordinary Rule 30 from that row instead
reports exactly for u < d, with the same deadline and no other
matches. Thus `critical` characterizes a necessary high head by
u = d. The intervention is a diagnostic on another orbit.

`displayed` realizes any finite sequence of these successive
unmarked heads starting at pass 1 by using complementary low input
digits. `controlsAll` extends its last value for any requested number
of further passes. If the last value is high, every one of these
generated heads is individually necessary for the eventual report.
Only the fixed Grid program and this input language are covered.
The relation does not claim a bounded-window decoder for the whole
queue, or a compiler for arbitrary marked tables.

## Independent replay

Run `python -m unittest tests.python.compass_bell.test_compass_bell_crest_borrow`.
The physical tests use the repository's compiled `hidden_tile_pin`
and `orbit_fast`. The larger diagnostics

    python -m research compass_bell_crest_borrow 2 0 1
    python -m research compass_bell_crest_borrow 2 0 1 --edit 1

inspect literal binary CTS heads, sample the physical cells, exclude
earlier reports by checking the first 64 detector bits at every
earlier tick, then check all 193 bits at T. The second run flips
only the reached high cell. The finite replay ends at T. The
all-time statements are Lean theorems.
