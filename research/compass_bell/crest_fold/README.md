# Fold

A fixed binary eight-phase cyclic tag program compares any finite
list of pairs of unary tallies. No common bound, number of rounds or
winning pair is an input. Positions start at zero.

Write U = 1000, D = 0010, S = 01000000, P = 00010000 and Q = 00000001.
The appendants in order are the empty word, S, D, PQ, U, two empty
words and QP. The mark phase is 5. Concatenate U^m D^n S U^n D^m
for every pair (m,n), then append P.

An odd sum m+n puts the live 1 of S in phase 5. An even sum makes the
source generate U^(m div 2) D^(n div 2) and a fresh marker, followed
by its mirror. The body doubles by P → PQ and Q → QP on every whole
pass. The first alarm is therefore the first unequal digit in order of
increasing binary place, then pair order. On a negative instance the
live source tape grows without bound. Even a single pair with both
tallies scaled by any fixed power of two defeats a finite-state tester.

The physical installer parses the tape, projects individual digits
and uses quotient lengths to insert idle records. It installs all
possible tests through the bit length of total mass M (at least one
round). Positions and idle runs thus contain information about the
tallies. No comparison outcome is required by the installer. For N
pairs and h rounds, the record count R is at most 8M + 2hN + 2.
The finite patch has width 100344 + 164276R + 2 times the tape length.

Each record compares the raw digits a,b by installing the three
Restart bits 0,a,1-b with threshold one. Every tie re-arms the
stationary detector on sites −11 through −3 after 41069 ticks.
Command j starts at 41069 times the quotient j div 4 plus the entry
indexed by j mod 4 in (0,22644,24021,32545). A mismatch reports at
the start of its genuine marked command or 1376 ticks later. The
functional simulation uses the separate history tag to identify
input and elapsed time. The detector is a direct local observation.

The separate diagnostic resets just site −2 sixteen ticks before
a late report. This cancels it, restores the stripe by tick 19 after
the edit, and preserves every later record at its original time.
The unedited construction uses no such operation.

Run `python -m research compass_bell_crest_fold 2,0` for an independently
evolved first report at tick 393641 for source command 37. The
replay also reads the reached packets after each successful handoff.
The Lean proofs cover every later tick of the negative cases.

This construction has one fixed table and structured initial tapes.
It does not supply a universal compiler for arbitrary tag tables.
