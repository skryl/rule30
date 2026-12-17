# One slot per input bit for the two-counter Fold machine

The [Fold program](../fold/README.md) can run without a prepared
sequence of upper transfer sizes. At any chosen input width the
entire program layout, number of slots, patch boundaries, recording
sites and detector date are fixed. Each original bit contributes
one command or the single opening head bit.

At a slot the generated bit returns to **the same site as the input
bit** after 26 Rule 30 ticks. This site becomes the low bit of the
updated Y. It is possible to reverse the intervening sign with a
single edit at any chosen slot. All later upper input bits are
preserved and all later output bits reverse.

## Binary input

Supply the bits of Y in little-endian order. Start with X zero.
[Fixed.binary](../../../Rule30/DoubleRelayFixedInput.lean) proves the
simulation for every word, including leading zeroes. The answer
is the parity of the number of set bits of Y.

A separate field convention supports two operands. For a fixed
split s put the s+2 low bits in Y and interpret the upper field as
a. The machine starts with X equal to `a*2^s`. The remaining
upper bank after the first drain has value
`a*2^s+floor(Y/4)`, exactly the concatenation of those fields
above the two low bits. The first balance in X thus uses units of
`2^s`. [Fixed.pair](../../../Rule30/DoubleRelayFixedInput.lean) gives the
ordinary 21-label machine, both stationary detectors, the exact first
date and the final bit `T(a) XOR T(Y)`, with T the Thue–Morse bit.
The chosen split is part of this interpretation.

## Layout and waits

The low bit q occupies the initial head. Let w be the number of
remaining bits, using one zero upper bit for the shortest inputs.
For an upper bit b with u further bits, set `c=2^u-1`. Allocate

```
(0 0 0 0 0) repeated c times
 0 0 0 d 0                     d = 2b
(0 0 0 2 2) repeated c times
```

After all upper bits append two zeros. These are the same signed
digits as in [Wire](../wire/README.md). Only d depends on that
input bit. The exact number of digits is
`m=10*2^w-5w-8` by [exactSize](../../../Rule30/DoubleRelayFixedTape.lean).
The patch is exponential in binary width. Its two exteriors remain
fixed at period 143 to the west and blank to the east.

Each active group of five instructions takes 65 ticks. At each
pass only the required initial portion of each capacity is active.
The remaining groups contribute waiting time. Both kinds of unused
groups preserve the incoming bit. Once the terminal upper value
is zero, all later zero slots are transparent.
[Fixed.sim](../../../Rule30/DoubleRelayFixedSim.lean) verifies positive
duration and continuous detector silence between ordinary steps.
[pay](../../../Rule30/DoubleRelayFixedSource.lean) and
[transfer](../../../Rule30/DoubleRelayFixedRead.lean) recover the numbers
of active groups from the unconsumed bits of the **current row**.
This uses a search through the remaining digit bank. The mapping
of instruction boundaries to physical time still has variable
waits. A local controller that selects these waits without reading
the suffix remains open.

## Raw sites and a single edit

The signed commands are staged by the existing triangular inverse.
It is important to distinguish two kinds of input locations.

* In the initial row, number the command slots j from zero. Let C be
  the initial head. For each input-bearing command, the raw cell at
  `C-22j-18` is that bit XOR a mask depending only on earlier upper
  bits and the width. [separation](../../../Rule30/DoubleRelayFixedSlot.lean)
  identifies the first differing bit with the rightmost disagreement
  of the physical rows. [independent](../../../Rule30/DoubleRelayFixedMask.lean)
  proves every simultaneous assignment of the designated raw cells
  and head has a unique legal input of that width. Changing a raw
  assignment can require changes to other cells of the initial patch.
* At tick `t=13j` the unmasked input b is at `J=C-9j-18`. The
  incoming low bit q is at `J+18`. The actual sign at tick `t+24`,
  site `J+2`, is `b XOR q`. At tick `t+26` this sign reappears
  at J itself. [overwrite](../../../Rule30/DoubleRelayFixedContact.lean)
  proves all four readings.

[Fixed.fork](../../../Rule30/DoubleRelayFixedLoop.lean) toggles just that
written sign. The scan has the same X and opposite Y. Whenever X
is positive, the transfer back to Y ends with the original balance
doubled and the changed bit as its low digit. `changed` shows every
later slot has the same unmasked input, opposite incoming low bit
and opposite output. `intervention` covers any slot, including
padding, with all previous column samples retained. A change in
padding is a detector experiment after the active transfers finish.

## Common receiver

[Fixed.rhythm](../../../Rule30/DoubleRelayFixedBoard.lean) gives the 11-tick
rhythm at site 2. All widths use that one site. At fixed width the
common date is `D=13m+53+26*Window.index(13m)`. A positive run
starts its first 00 there at D, with the first missed high at D+1.
The spatial alarm at sites 1 through 3 first fires at D. Negative
runs remain on the original rhythm forever.

```sh
lake build Rule30.DoubleRelayFixedSource
python3 -m unittest discover -s tests -p test_double_relay_fixed.py -v
python3 -m research double_relay_fixed 13 --width 3
python3 -m research double_relay_fixed 13 --width 3 --rank 1 --edit 1
```

For the input 13 and three upper slots, the writes are

| Site J | Input tick | Original b | New bit at J, 26 ticks later |
|---|---|---|---|
| 6914 | 234 | 0 | 1 |
| 6689 | 559 | 1 | 0 |
| 6599 | 689 | 1 | 1 |

The unedited first pair begins at 13898. Reading the same input
with split one gives X equal to 2 and Y equal to 5. Flipping the
second sign at tick 583, site 6691 changes the final two outputs
to 1 and 0 and makes the detector silent forever.
