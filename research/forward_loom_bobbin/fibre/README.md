# Two Fibonacci passes and a limit on Bobbin controllers

[Bobbin](../fifo/README.md) can apply the substitution
0 → 01 and 1 → 0 twice to an arbitrary binary word. The digits
are one-position FIFO residues. One common controller precedes
the data. Both very short prefixes in this construction are
consumed.

A tempting idea is to make a single prefix copy itself in the
same pair of sweeps. **That cannot work**, even if its copy can
appear anywhere in its own output and there is no bound on either
side of the copy. This is a statement about the Bobbin source.
It leaves open a changing controller, a longer cycle or feedback
from the data. It gives no stationary Rule 30 alarm by itself.

## Raw growth

Write 3 at the right boundary of the FIFO and start the residue
word with 00003 11112 followed by the independent data v. The two
leading groups consist of five residues each. At the first
sweep the opening 00003 writes 3333 and advances the boundary
phase to 4. At the second sweep these four threes disappear and
restore phase 3. While the prefix is doing this, the two phases
entering the rest of the word are 4 and 3.

| Residue | First sweep at 4 | Second sweep at 3 |
| --- | --- | --- |
| 0 | 4 | 01 |
| 1 | 1 | 0 |
| 4 | 12 | 04 |
| 2 | 0 | 3 |

The group 11112 therefore generates the next 00003. The data
itself undergoes the Fibonacci substitution. A second pair of
sweeps consumes that generated 00003 and grows the data once
more. For v = 01 the actual FIFO after each pair is

    00003 11112 01
    00003 010
    01001

`Fibre.literal` starts at a binary X/Y input and establishes
the exact final FIFO after six real generations, including the
two initial encoding sweeps. `single` and `twice` work at the
FIFO level. The phase action at 4 then 3 keeps the whole
alphabet {0,1,4} passive. The opposite order keeps {1,2,4}
passive and grows 1 → 4, 4 → 41 and 2 → 12.

## Why a controller cannot copy itself

Read a candidate prefix w from left to right. Supply two entering
write positions p and q, one for each sweep. Each digit determines
the next pair of phases and produces up to four output digits. The
second sweep consumes only the first sweep's children. The two
positions at the end are the phases entering the data.

`Fibre.obstruction` proves the following for all words and both
orientations. If the two phases at the end are (4,3) and the
output contains w as a contiguous factor, the beginning phases
were already (4,3). The same implication holds for (3,4).
`Fibre.switch` rules out an exchange between them. `noncopy`
places this constraint on two successive generations with any
passive data suffix. The claim concerns a copy produced by the
prefix itself. It allows a design in which the operand helps
build the next controller.

The proof compares the output to a requested left margin followed
by the input. Mismatches are permanent. While the input is longer,
the missing digits constrain the next match. At a return to equal
length or an output lead, the digit just consumed must occur in
its own emitted word. There are 25 possible occurrences over all
phase pairs and digits. `checked` tests each occurrence for both
orientations. If the output is longer, its first outstanding
digit forces the next input. `finite` checks closure of the 19
short nonempty leads. The two passive alphabets cover the
remaining leads, including arbitrarily long ones.

## Replay

```sh
python -m research forward_loom_bobbin_fibre 01
python -m research forward_loom_bobbin_fibre 0011 --single
python -m unittest test_forward_loom_bobbin_fibre
lake build Rule30.ForwardLoomBobbinFibreSource
```

The script generates the 19 finite cases independently and replays
the five binary appendants. For 01 the initial FIFO is ready at
command 291, the first substitution finishes at 424 and the second
at 499. All command numbers count from zero.
