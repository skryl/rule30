# Loading a cleared result back into the accumulator

A 2900-tick block accepts **any finite right word**. The block
writes two inputs, clears the live register and retrieves any Boolean
function of the inputs into site 2. A further NAND write can consume
the result immediately. Throughout the computation the detector
watches 01 at sites 0 and 1 on every tick.

    python3 -m research watch_load 6,1,1 '1?' --word 0
    python3 -m research watch_load 6,1,0 '1?' --word 0
    python3 -m research watch_load 6,1,0 '1?' 8,1,1 '?'

A triple gives the four-bit truth table g and two bits a and b.
Entry a + 2b gives the result. Subsequent characters are ordinary
[accumulator instructions](../store/README.md). Table 6 is XOR. In the
first example the XOR loads 0, the following NAND with 1 writes 1
and the first report occurs at tick 3001. In the second the XOR
loads 1 and the NAND writes 0. The detector remains silent forever.
In the last run a second load executes after the negative test. Its
AND result triggers the first report at tick 6001.

## Where the inputs go

| Tick | Sites and operation |
| --- | --- |
| 0 | Begin with site 1 blank and a finite word starting at site 2. |
| 2394 | Site 2 holds 1 regardless of the original word. Site −5 holds a. |
| 2494 | Site 2 holds NOT a. Site −5 holds b. |
| 2594 | Site 2 holds NAND(NOT a, b). Begin the clear. |
| 2694 | Site 2 holds 0. The four rows agree everywhere through site 32 for a fixed continuation. |
| 2900 | Site 2 holds g(a,b). The entire pending program is ready. |
| 3000 | If the next instruction was NAND with c, site 2 now holds NAND(g(a,b), c). |

At the end of the clear all sixteen results coexist in the right
word, even when the input word was empty. They are present at these
sites independently of the chosen continuation.

| Table | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | A | B | C | D | E | F |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Site | 50 | 41 | 39 | 42 | 70 | 88 | 71 | 66 | 33 | 46 | 43 | 52 | 68 | 40 | 45 | 34 |

The result reappears after a 206-tick sequence selected by the
opcode alone. Equality at the indicated sites is proved on the
encoded runs. Other cells in the upper word can also influence this
step. The separate single-cell intervention theorem for the
[pass-count construction](../store/README.md) concerns a different code.

## Why the same code works on arbitrary data

The initial command holds site 0 high for 2385 ticks after one low
tick. Every nine high ticks secure another alternating pair near
the station. This gives 530 known bits, of which 522 remain after
two ordinary passes. The three instructions consume at most 300
more bits of agreement. The decoder needs 206 ticks and leaves 16
known bits. Thirteen suffice for the [register invariant](../store/README.md).
All higher right-hand data are allowed.

The Lean proofs check the finite tables by kernel reduction and
extend them to all upper words and all continuations. The physical
run of the Python program is an independent evolution of the entire
required cone, with a second check against the pulse recurrence.
The input has the same fixed period-155 left tail and blank right
tail as the [pass controller](../program/README.md).

## Theorems

Import `Rule30.WatchBatch` and open
`Rule30.Watched.Control.Store.Replay`.

* `restore`, `rearm` and `readout` certify finite pulse blocks
  with arbitrary upper data.
* `cleared`, `simultaneous` and `station` locate the stored and
  reloaded values on the same orbit.
* `write_back`, `chain` and `schedule` apply the result to the
  next instruction or an arbitrary store program.
* `follow`, `timing` and `wall` handle arbitrary interleaved loads,
  writes and tests. Each load counts as 29 intervals and each ordinary
  instruction as one. Each interval lasts 100 ticks. A positive
  test reports one tick after entry. A negative final test proves
  permanent silence.

The gate operands and finite instruction stream are supplied in the
left patch. A new load starts with its own preparation, which
overwrites the current low register. Ordinary instructions following
a load use the value directly. The construction does not establish
an unbounded interpreter driven by changing data.
