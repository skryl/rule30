# Compiling other cyclic tag programs into Bobbin

A finite test on the appendants of a cyclic tag program can prove
that a translation of **every aligned input**, of arbitrary length,
has the same exhaustion answer under the five rules of
[Bobbin](../../forward_loom_bobbin/fifo/README.md). A ten-rule example also
admits the converse translation from every Bobbin input.

## The test

Choose a nonempty list of residues modulo five for each source rule.
Encode a pending one at phase i by the list for i. Skip zeros, but
count every bit when assigning phases. Keep an allowed relation
between the next source write position j and the Bobbin write
residue q. A tape at source command t has j equal to t plus its
length, modulo the number of source rules.

For each source rule i and each allowed pair (j,q), apply Bobbin's
residue operation to the code of i from q. Check two conditions.

1. The resulting FIFO equals the encoding of the entire source
   appendant starting at j.
2. The new Bobbin residue is allowed at j advanced by the length
   of that appendant.

This is the only rule check. A zero on the source consumes no
active Bobbin positions. A one consumes exactly as many as its
code contains. The previous tail stays in front of the emitted
codes. [Code](../../../Rule30/DoubleRelayBobbinCode.lean) proves this for
individual commands and generations. [Run](../../../Rule30/DoubleRelayBobbinCodeRun.lean)
proves both directions of exhaustion, including the final queue
of zeros, which has no encoded highs.

[Input](../../../Rule30/DoubleRelayBobbinCodeInput.lean) translates the chosen
write residue and coded queue of length L into at most 5L+4 X/Y
records and one trailing zero. The total binary length is at most
25L+21. Exactly two Bobbin generations install the selected state.
The compiler never needs to execute the source. Distinct source
words can have the same code, and separate source commands may
correspond to the same Bobbin time.

## Ten rules

Use an even-length input. The next write position 2q corresponds
to Bobbin residue q. Rule 2r has code r. Rule 2r+1 has code r+2,
r+3 modulo five. All offsets in the table start at zero.

| Rule | Code | Appendant length | One offsets |
|---:|---|---:|---|
| 0 | 0 | 10 | 0 |
| 1 | 23 | 12 | 2 |
| 2 | 1 | 10 | 4 |
| 3 | 34 | 12 | 6, 8 |
| 4 | 2 | 10 | 2 |
| 5 | 40 | 20 | 4, 6, 10 |
| 6 | 3 | 2 | None |
| 7 | 01 | 10 | 0, 4 |
| 8 | 4 | 10 | 1 |
| 9 | 12 | 20 | 4, 12 |

For example start with a 14-bit word whose only one is at offset
8. Rule 8 at command 8 makes just **one** child at absolute
position 15. It represents the two Bobbin residues 4,0. When the
child reaches the front, rule 5 creates **three** ones representing
4,0,2. The Bobbin input for this example is XXYXXXX followed by a
single zero. The three FIFO states occur at Bobbin commands 71,
75 and 86.

[Rotate](../../../Rule30/DoubleRelayBobbinCodeRotate.lean) proves that a
rotating dictionary with five banks of m entries needs only
the rule checks at tail zero. When the first entry is the
singleton zero, placing each Bobbin bit m positions apart gives
an exact exhaustion reduction in reverse. For
[Ten](../../../Rule30/DoubleRelayBobbinCodeTen.lean) this replaces each bit b
by b0 and works for **every** original Bobbin tape.

This is a reduction between symbolic tag programs. It leaves
decidability of Bobbin exhaustion open and supplies no physical
Rule 30 installation for arbitrary input.

```sh
lake build Rule30.DoubleRelayBobbinCodeTen
python3 -m research double_relay_bobbin_code --commands 17
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_code.py'
```
