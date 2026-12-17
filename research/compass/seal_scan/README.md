# Checking binary edge measurements with forward positions

Fix a marked program and apply the [Sentinel](../sentinel/README.md)
compiler. The resulting test on binary edge measurements needs only
forward reads and finite control for this fixed table. There is no
reconstruction of a large candidate number for comparison, nor a
counter for the instruction index.

The inputs to this part of the reader are the two integers s and e
from [Seal](../seal/README.md), presented **least significant bit first**.
The physical gate bit and the alignment test remain the same.
Measuring the two absolute edges L and R and supplying

```
s = (4 − L − R) / 64
e = floor((R − L − 8) / 64)
```

are still external operations. The program is fixed in the reader.
This differs from Seal's single reader that recovers the program
from the measured initial index.

## Reading a tape

Each number has six-bit groups. Take its residue modulo 13 in a
forward pass, adding and subtracting successive groups alternately
since 64 = −1 modulo 13. Another position skips the initial zero
groups, advancing the cyclic phase and alternating a sign. The next
group must be odd. Clear its low bit to undo Bell's increment.

At every data group d the current residue r gives a proposed bit.
Residues 1 and 3 mean one, 4 and 10 mean zero, and 0 ends the tape.
The table's designated phase distinguishes the two choices in each
pair. Reject other combinations. Update the residue by adding the
current sign times 63−d modulo 13. The new residue supplies the
lookahead. Require d to agree exactly with Bell's digit rule on
the two consecutive symbols and phases.

## Reading the history

The unconsumed suffix is a binary terminal. Write T(u) for the
terminal containing history u followed by the fixed program. Its
recurrences are

```
T(0u) = 2T(u) + 14
T(1u) = 2T(u) + 40
```

All terminals are even. At a suffix x = T(u)+c the carry c is
initially zero and never exceeds 40. For each history bit, check
the parity of x against c. The next bit is one exactly when x and c
agree modulo four. Skip one bit of x and replace c by the integer
quotient of c plus 14 or 40 on division by two.

A separate position at the start of the same index consumes one
six-bit zero group per history bit. As soon as this position sees
an odd group, compare the remaining suffix to the fixed empty
terminal plus the carry. Thus the number of decoded bits matches
the address without storing the length.

## Comparing streams

Read the history u then the tape v on one side. Read the initial
tape then the output selected by a second copy of u on the other
side. Require equality bit by bit and simultaneous exhaustion.
Independent positions on the unchanged binary inputs supply all
repeated streams. At fixed table size each component uses only a
cyclic phase, a bounded carry or residue, and fixed-size digit and
appendant buffers.

The Lean proofs establish exact decoding even on malformed candidate
indices. [Tail](../../../Rule30/CompassSealScanTail.lean) handles the terminal,
[Parse](../../../Rule30/CompassSealScanParse.lean) the tape grammar,
[Shift](../../../Rule30/CompassSealScanShift.lean) the address, and
[Read](../../../Rule30/CompassSealScanRead.lean) their composition.
[Rows](../../../Rule30/CompassSealScanRows.lean) gives the equivalence with
marked reachability at every input. [Residue](../../../Rule30/CompassSealScanResidue.lean)
supplies the forward modular scan. The formalization uses natural
numbers for unread suffixes and lists for the emitted streams.
It does not formalize a separate hardware cost model.

The Python reader implements the component streams as generators.
Replays use the proved periodic representatives for the upper gate
and the two edge laws. The second tick below is the first accepted
high on the compiled four-rule example.

```sh
lake build Rule30.CompassSealScanResidue
python3 -m unittest discover -s tests -p 'test_compass_seal_scan.py'
python3 -m research compass_seal_scan 1 3349817324370788507912580200773431674521024752882942598236554345445289889
```

The test is global. It does not give a finite local halt signal.
