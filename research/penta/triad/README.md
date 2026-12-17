# A universal source with one XOR register and three children

[Triad.universal](../../../Rule30/PentaTriadSource.lean) reduces two-counter
halting to a fixed finite table. Every input token changes a **single
Boolean register** by XOR with a fixed bit, emits at most three tokens,
and may report at that token. The next sweep reads those outputs in
order, starting with the previous sweep's final register. Once halted,
every active token reports on every later sweep. This is a symbolic
source theorem. A realization by autonomous Rule 30 remains open.

The motivation is to simplify the wiring of [Drum](../drum/README.md).
There is no end-of-generation operation, empty-tape search, marker or
reset. Pad each output to three slots with transparent blanks and the
entire long-distance routing problem has the form

    child i of visit j goes to visit S + 3j + i

Here S is the initial number of tokens. A blank changes no state, emits
three blanks and stays quiet. Keeping blanks increases the running time.
The two-counter proof uses the word after deleting blanks. The replay
checks both layouts and the parent address formula.

## How the register is used

The code for a counter is a word, three separator marks, and a mirrored
copy of the word. Zero uses L. One increment replaces L, R, U and V by
U, LUR, V and LVR respectively, reversing each image on the back copy.
Each cell also carries the program label and which counter it belongs
to. [The alphabet](../../../Rule30/PentaCounterDefs.lean) is finite for every
fixed program.

An increment needs one sweep. A conditional decrement needs four.


1. **Decode.** On the selected counter, L and R toggle the register
   and disappear. U and V decode differently inside and outside a
   pair. Thus LUR yields R and a lone U yields L. On a zero counter,
   the lone L sets the register before the middle. The middle records
   the zero answer and restores the two missing Ls if needed. The back
   returns the register to zero. The other counter passes through.
2. **Read.** The new answer token toggles the register exactly when
   the test was zero. This leaves the answer in the register for the
   entire next sweep.
3. **Broadcast.** While the register is unchanged, each token takes
   the corresponding successor label. The answer token survives.
4. **Clear.** That same token toggles the register again and produces
   three middle marks with the chosen label. The register finishes
   low, ready for the next instruction.

The [return proof](../../../Rule30/PentaTriadReturn.lean) composes these last
three passes over arbitrary word segments. [Instruction](../../../Rule30/PentaTriadInstruction.lean)
verifies both choices of counter and both exits. [Halt](../../../Rule30/PentaTriadHalt.lean)
shows that a halted configuration rewrites itself unchanged. The
Boolean in [read](../../../Rule30/PentaTriadPass.lean) summarizes the existence
of a reporting token for the proof. Each token's actual report only
needs its own label and the register value on entry.

```sh
lake build Rule30.PentaTriadSource
python -m research penta_triad 1 0
python -m unittest discover -s tests -p test_penta_triad.py -v
```

The example transfers one unit from X to Y. Scans 0 through 8 are
silent. Each scan from 9 onward reports at all ten active symbols.
