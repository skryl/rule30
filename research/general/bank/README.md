# Two writes to the same pair and a return to the next gate

[Watch a write change the next visit](https://rule30.computer/#circuits?demo=storage&mode=bank&word=10&flip=1&t=32)

Set U and V at sites 0 and 4. Five ticks later the same two
right-moving rays carry **U XOR V** and **V**. At tick 32 a gate
to the left reports **(NOT U) AND V** and **U AND (NOT V)**.
The next marker returns the controller to the same writing operation
after one, two or three rounds. One fixed periodic left background
and one blank right background work for all four inputs.

[Replay the controller](recurrent_bank.py) · [Read the feedback proof](../../../Rule30/Crossing/Feedback.lean) · [See simultaneous banks](../../../Rule30/Crossing/Parallel.lean)

```sh
python3 -m research recurrent_bank 10
python3 -m research recurrent_bank 10 --visit 1 --second 00
```

The first run has no intervention. In the diagnostic, change one
bit at the second visit. At tick 108, sites −48 and −44 carry
`10`. At tick 109 the low cell has become the mode of the command
`001110`, read by the register `01101`. At tick 113 the same two
rays at −43 and −39 again carry `10`. Change only site −43 to zero.
At tick 140 the gate at −62 and −58 now reports `00` in place
of `01`. The next opportunity to write a pair arrives at tick 180
instead of 216.

## What returns

A round takes 36 ticks and moves 16 physical sites to the left.
Each marker is sampled 32 ticks into a round. Its two bits occupy
sites four apart. The possible pairs rotate indefinitely in order
`01`, `00`, `10`, then back to `01`. Four ticks after a `10`
marker, the entire bank is ready again. This includes the unchanged
program extending infinitely to its left.

| U,V at the visit | Five ticks later | Marker pair at tick 32 | Next visit |
| --- | --- | --- | --- |
| 00 | 00 | 00 | 72 ticks |
| 01 | 11 | 10 | 36 ticks |
| 10 | 10 | 01 | 108 ticks |
| 11 | 01 | 00 | 72 ticks |

There is a diagnostic for *every* visit. Replace the first pair
with any U,V and its second write with any B,E. The marker bits
32 ticks after the visit become

    (NOT U) AND V
    U AND (NOT V) AND B

E has no effect on these two outputs. The first two bits and B each
affect the high output in a suitable context. At tick 32+108m,
sites −14−48m and −10−48m relative to the visit show those same
results, with two other markers between consecutive measurements.
After any of the sixteen choices, the complete interface is restored
for the next visit. No external reset of the program is needed.

## Inside one round

Use coordinates y = x − t. A cell on ray y has next value
equal to its current bit XOR the OR of the next two bits to its
right. The first write occupies rays 0 and 4 in a 13-cell word
`U110V11010001`. At the next tick, when V is zero, the first
eleven cells spell `(NOT U)01110 01101`. This is a command to
the [moving register](../../moving/overview/README.md). Its low result four ticks
later equals U. The full five-tick calculation for all four input
pairs includes 46 cells of control to the left. The exact control
word there also depends on the data. This matters when the second
low result is used by the following gate.

The markers `01`, `00` and `10` are the words `01101`, `01100`
and `111001100101`. They are preceded by a 52-cell command block,
packed low site first as `0x771bb07d48ca3`. Its last six cells
give the command `101110`. After four ticks the marker has supplied
the next pair. Only `10` needs to recreate the full 13-cell bank.
The other two markers write the shorter records that advance the
cycle. The intervening transitions are verified with an arbitrary
continuation beyond every specified word.

The controller advances 52 cells leftward in y in 36 ticks.
For every i < 0, the bit at y = i − 52 after 36 ticks equals
the initial bit at i. Thus a 72-cell window determines each earlier
initial bit by XOR. The periodicity proof bounds the left cutoff
plus the period by 52 + 2⁷². The replay computes the required prefix
and can check it independently by inverting successive blocks.

## One orbit with growing numbers of banks

Use the initial pair `10` and never intervene. Number the rounds
from zero. Define K(0) = 0 and

    K(i+1) = K(i) + 3 · 2^(65 + 104 K(i)).

At tick 36 K(n), every ray −52 K(i) for i ≤ n starts a bank,
simultaneously. The newest bank has its complete left program.
At the older banks the proof gives K(i)+1 rounds of program.
All the addresses remain fixed in the moving frame as n grows.

The spacing is deliberately enormous. With a blank right tail,
a prefix of length d behind the right edge returns after 2^d ticks.
A later bank visit at K(i+1) therefore coincides with a return of
the earlier bank and all its certified program cells. The program
at that address can be used for more rounds as i increases.

For an array of independent data, take one such row as a new
initialization and put a raw pair at each bank. The new leftmost
bank starts at site zero to keep the same background phase for all
sizes. Only the two data cells per bank vary. The entire array
runs autonomously. At every common period all banks recover their
input pairs and their local programs. The second write at every
address can also be changed in one diagnostic copy. Its later gates
obey the formula above for every bank simultaneously, including
after arbitrarily many common periods. The replay tests compact
finite windows side by side to avoid the sparse array's waiting time.

The unedited growing orbit makes copies with the same pair.
The independent array needs its initial data. The controller
retains three phases and each return restores the same register.
An autonomous rule for choosing new independent writes, routing
between banks and detecting halting at a fixed site remains open.

| Lean file | Main result |
| --- | --- |
| [Cycle](../../../Rule30/Crossing/Cycle.lean) | First and second writes, reread command and subsequent gate |
| [Bank](../../../Rule30/Crossing/Bank.lean) | Two direct inputs, fixed tails and a complete new controller after every choice |
| [Feedback](../../../Rule30/Crossing/Feedback.lean) | Repeated visits and the physical effect of both changes |
| [Window](../../../Rule30/Crossing/Window.lean) | A finite bank returns with a certified remaining program |
| [Addresses](../../../Rule30/Crossing/Addresses.lean) | Simultaneous banks in one growing trajectory |
| [Board](../../../Rule30/Crossing/Board.lean) | Independently loaded banks on common fixed backgrounds |
| [Parallel](../../../Rule30/Crossing/Parallel.lean) | Parallel diagnostic writes and persistent downstream results |

```sh
lake build Rule30.Crossing.Parallel
python3 -m unittest discover -s tests -p test_recurrent_bank.py -v
```
