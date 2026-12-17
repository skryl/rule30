# Passing a raw result to the next gate

[Follow the returning bit](https://rule30.computer/#circuits?demo=programs&mode=forward&word=717171707171&state=1)

At every instruction boundary, one Rule 30 cell holds the previous
Boolean result. Three cells immediately to its right read `001`.
The entire suffix beyond them is free. A two-tick return path takes
a copy of this result one cell right, inverts it, and brings it back.
The returned cell supplies the operand for the next gate.

[The Lean proof](../../../Rule30/Forward.lean) covers arbitrarily many gates on
one orbit. It also proves that a change to any of the three cells on
the return path substitutes a new operand for the rest of the program.

## Try it

```sh
python3 -m research forward_gate 111011 --initial 1 --extra 2
python3 -m research forward_gate 111011 --initial 1 --extra 2 --flip 1 write
python3 -m research forward_gate 0101 --gates 76e8 --initial 1
```

The first command uses NAND throughout. At each instruction the next
bit of the input string is the second argument. A 1 inverts the
current result. A 0 sets it to 1. The second command flips one site
at tick 327 in a diagnostic copy of the first experiment.

| Tick | Result site | Ordinary | Edited | First input at site t |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 1 | 1 | 1 |
| 312 | −144 | 0 | 0 | 1 |
| 624 | −288 | 1 | 0 | 1 |
| 936 | −432 | 0 | 1 | 1 |
| 1248 | −576 | 1 | 1 | 1 |
| 1560 | −720 | 0 | 0 | 1 |
| 1872 | −864 | 1 | 1 | 1 |

The fourth command, NAND with 0, erases dependence on the edit. For
a change to a return cell, `sensitivity` proves the exact criterion
at every later clock. The two results differ precisely when all the
intervening NAND arguments are 1.

## Physical layout

Supply a hex truth table per command, with bit index `2*x+y` for
operands `x,y`. The 16 tables include NAND (`7`), XOR (`6`), OR
(`e`), AND (`8`) and the first projection (`c`). A fixed gate and
external argument `y` select one of four 456-site packets, according
to the outputs for the two possible incoming operands.

| Output on 0 | Output on 1 | Action | Packet in increasing site order |
| ---: | ---: | --- | --- |
| 0 | 0 | Clear | `AABAABABABABABABBABBABAAABB` |
| 1 | 0 | Flip | `AABAAABAABBABBABBABBABAAABB` |
| 0 | 1 | Hold | `AABAABABABABABABBBABABAAABB` |
| 1 | 1 | Set | `AABAAABAABBABBABBBABABAAABB` |

These packets also implement a **multiplexer with two independent
inputs**. Choose a bit a for a zero operand and b for a one operand.
Start from Clear. If a is 1, flip the 54 cells where Clear and Flip
differ. All are at offsets 84 through 207. Independently, if b is 1,
flip the 12 cells where Clear and Hold differ, at offsets 294 through
315. Applying both changes yields Set. Every packet cell depends on at
most one of a and b. The other input, the returned operand x, selects
which of those two values becomes the next operand. The theorems
`separate` and `mux` prove this operation and continuation.

Use `A = 10110010000011` and `B = 10110010110000010011` here.
The words are a phase and cut of the period-12 family in the
[packet computer](../../general/packets/README.md). This register uses a different cut.

Put the initial four sites `x001` at 0 through 3, with zeros farther
right. Put the first command at sites −456 through −1. Put the next
command immediately to its left, and so on. Repeat Hold on the far
left. The compiler uses only the gate and its supplied argument, never
the running result. For a fixed gate, each packet cell is constant,
a copy of `y` or its complement. The only initial cell depending on
`x` is site zero.

At clock k, let t = 312k and j = −144k. The following samples hold
throughout the program and beyond it, including k = 0.

| Tick | Site | Reading |
| ---: | ---: | --- |
| t | j | Current operand x, followed by 001 |
| t | t | Original operand, with blank right tail |
| t + 14 | j − 8 | Copy of x |
| t + 15 | j − 7 | Complement of x |
| t + 16 | j − 8 | Returned x |
| t + 312 | j − 144 | Next result, followed by 001 |

The command stream and return path work with arbitrary bits after
the three guard cells. The second reading on the rightward ray uses
the blank tail. With this tail the rightmost four sites cycle every
four ticks in a frame moving right at speed one.

## What each intervention establishes

For any new bit z, make one change in a separate copy of the orbit.

* Set the copy at tick t + 14 to z. The write becomes its complement,
  the return becomes z and the gate receives z.
* Set the write at tick t + 15 to the complement of z. The return and
  gate input become z.
* Set only the return at tick t + 16 to z. The gate receives z even
  though the copy and write are unchanged.

In all three cases the following instruction starts with the resulting
four-cell word and the full unread command sequence intact. The
certificates use [one- and three-tick bounds](../../../Rule30/Stride.lean)
on the prefix independent of arbitrary cells farther right. The
[kernel checks](../../../Rule30/ForwardKernel.lean) verify ordinary instructions
as well as all cases of the three interventions. See `program`,
`change_copy`, `change_write`, `change_return`, `resumed`,
`simultaneous`, `fixed_tails` and `retained` in
[Forward.lean](../../../Rule30/Forward.lean).

The result feeds every later gate until an operation overwrites it.
The program stream remains fixed at initialization. A writable
unbounded tape and a stationary halt detector are still open.

```sh
python3 -m unittest discover -s tests -p 'test_forward_gate.py' -v
lake build Rule30.Forward
```
