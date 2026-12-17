# A permanent pilot for the base-six history

`Rule30.Two.Six.Pilot.Cone.single_row` proves the following equivalence for
every finite stored two-counter table and every input. The machine halts
if and only if at some ordinary Rule 30 tick a Boolean check accepts the
current finite support word. The observer gets only that word, read from
the rightmost one through the leftmost one. Both tails are blank.

The installation and the checker are separate. The installation stores only
the table, packed initial registers, initial label and end marker. The checker
recovers them without simulating a candidate installation to its current age.
It can skip large parts of a claimed history, even if the skipped symbols are
malformed.

This remains an external computation. Finding both endpoints, addressing
moving rays, projecting them to other phases and checking an unbounded
sequence of labels are substantial operations. The result leaves open a
fixed local alarm and an autonomous physical instruction controller.

## Why the pilot survives

Write W for the distance from leftmost to rightmost one. Both edge ones move
outward at unit speed, so the integer part of W/2 advances by one per tick.
In right-moving coordinates the j-th ray has period 2^(j+1). Its address
is the rightmost difference after 2^j ticks.

For each j, sample its value at a future delay

    2^(j+1) − (floor(W/2) mod 2^(j+1)).

`Pilot.invariant` proves this entire tape is unchanged at all times on any
calibrated board. Each requested bit needs only one finite residue of the
current width. The corresponding time shift is bounded independently of
age. Computing the bit may still require an exponentially large column.

For a binary input of length J, start the short encoder of
[TWO_SIX_LOG.md](../log/README.md) at its usual phase plus the initial
floor(W/2), reduced modulo 2^J. This leaves the patch width unchanged.
`Pilot.number`, `Pilot.program` and `Pilot.source` recover the table size,
instructions and original packed record from every row. After a boot delay
in 1 through 2^J all J raw bits simultaneously equal that input.
`Pilot.written` then gives the original six-response writer and its full
history at the strictly increasing dates `Pilot.date`.

## Sparse validation

`Pilot.single_row` composes pilot recovery with the original adjacent-record
audit. `Pilot.Cone.single_row` uses a smaller, independent test.

A row with label q begins with q+1 symbols equal to 6. The first row's digit
width comes from the pilot, and every step adds one digit. This fixes the
next label's address directly. The parser stops on a missing marker or when
its support-width fuel runs out. It needs no scan of a high digit field.

The checker works backward from a claimed halt. It compares all labels and
needs zero arithmetic digits of the final row. If k digits of the successor
matter, the preceding row needs

| Instruction on the preceding row | Required low digits |
| --- | --- |
| Increment or halt | k |
| Zero exit of a decrement | max(1,k) |
| Nonzero exit of a decrement | k+1 |

Multiplication uses the current and lower digits. Division reads one higher
digit. The low digit also decides every zero test. The label scan may read
the first digit independently to delimit a short label. Beyond the known
row width the mathematical digits are zero.

`Cone.Near.step` proves that agreement on the required prefix suffices for
the selected transition. `Cone.sound` uses this to show that an accepting
claim certifies the final label even at an intermediate physical tick.
`Cone.bound` bounds demand by the number of remaining steps. Consecutive
nonzero decrements can attain this bound. The checker need not certify
equality of the full claimed register sequence.

## A limit on uniform pilot precision

`Pilot.Limit.unbounded` gives one fixed four-label program separating
(k,k+1) from (k+1,k) for every k. It repeatedly decrements X and Y in
that order, halting on X zero and entering a loop on Y zero. The two
packed values are 3·6^k and 2·6^k. The initial digit lengths and physical
widths agree, as do the raw and pilot bits through the first k digits at
every common tick.

`Pilot.Limit.extension` shows that after fixing a raw prefix of length n
any finite continuation can be obtained by a delay divisible by 2^n.
Hence an accepting raw prefix on the first input recurs on the second
with the same low n pilot bits and the same width modulo 2^(n+1).

The precise obstruction concerns readers satisfying `Limit.Limited`.
At each acceptance such a reader can require any finite raw-ray prefix,
a width lower bound and the fixed width residue and pilot prefix. It
cannot solve both cases uniformly at bounded precision. This theorem
allows different lengths of raw evidence on each acceptance. It does not
cover a reader that uses arbitrary additional physical cells, unbounded
width residues or a different encoding.

## Reproduce

```
lake build Rule30.TwoSixPilotBound
python3 -m unittest tests.python.two_six.test_two_six_pilot
python3 -m research two_six_pilot
python3 -m research two_six_pilot --bare
```

The stored one-label halt example uses 37 initial cells and boots at tick
8,174, giving a 16,385-cell support word. The smaller external-table example
takes the X-zero exit to a different halting label. Its boot is tick 499,
and the next checkpoint is tick 937,907. A full independent Rule 30 replay
at that checkpoint yields 1,875,841 support cells and passes the sparse
reader. The bare example is a replay convenience. The Lean theorem includes
the table in the physical patch.

The Python backend caps the ray count at 24 by default and raises
`LimitError` if a measurement exceeds its budget. This can happen on a
spurious path as well as a long valid path. The formal checker uses finite
support fuel with no fixed cap.
