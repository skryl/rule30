# A generated marker controls the next decrement

[Dual.Example.physical](../../../Rule30/LampStopBankDualExample.lean)
proves a fixed stationary alarm for one complete four-label counter
program. The input has only a bitmap for X, consisting of 2^X marked
positions and any number of inert positions on either side. Y is
unused. Every X has a valid encoding. Positive X takes the first
nonzero branch, so the program needs a second test of the updated X.

| Label | Command | On nonzero | On zero |
| --- | --- | --- | --- |
| 0 | Decrement X | 1 | 2 |
| 1 | Decrement X | 2 | 3 |
| 2 | Increment X | 2 | 2 |
| 3 | Halt | — | — |

There are only two possible outcomes. X = 1 reaches halt after two
commands. Every other X reaches the unbounded increment loop.
This is why testing the second destination suffices for eventual
halting **for this program**. The construction does not realize
unboundedly many instructions on one Rule 30 orbit.

## The first bank is also a physical output stream

[Dual.front](../../../Rule30/LampStopBankDual.lean) expands each
initial marker into two actions of the [two-bit register](BANK.md).
Both registers start at zero. Write L for low and H for high.

| Initial bit | First action | Second action |
| --- | --- | --- |
| Marked | L ← L XOR 1 | H ← H XOR L |
| Inert | H ← H XOR L | H ← H XOR L |

The two identical actions on an inert token cancel. After k marks,
L is k modulo two and H is ⌈k/2⌉ modulo two. L therefore tests
whether X was zero and H tests whether the decremented X is zero.

A raw bit at each token reports whether it survives the first
decrement. It is high on the first, third, fifth and later odd
numbered marks, independent of the positions of inert bits.
[Dual.display](../../../Rule30/LampStopBankDualTape.lean) proves
equality of the whole sampled bitmap with the selected-axis
projection of the counter transformation. The output has exactly
2^(X−1) live marks for X > 0. The observation uses neither the
input bitmap nor a running parity. The alarm needs no bitmap
reader.

For m input positions the action count is N = 2m+1, including a
control action following the bank. An extra judge drives the
stationary detector. Number positions j from zero. The physical
address of each surviving-bit sample is

- time 42352j + 16838,
- site Bank.port(N, N−2j) − 5935.

This schedule depends on the layout alone. The samples are a
moving stream in spacetime. The detector itself watches the same
193 sites −194 through −2 at all times.

## Does the displayed mark matter?

Leave the ordinary run untouched. On a diagnostic copy, clear
one surviving bit at that exact site and tick. Continue with
ordinary Rule 30. The finite [plate certificates](../../../Rule30/LampStopBankDualCheck.lean)
cover both values of the previous high register. The
[recovery proof](../../../Rule30/LampStopBankDualRun.lean) shows
that the rest of the stock is restored. All later action boundaries
retain their low bit and complement their high bit.

For X > 0, [Dual.Example.erased](../../../Rule30/LampStopBankDualExample.lean)
therefore gives the opposite stored high bit, the same first
decision, the opposite second decision and the opposite stationary
alarm. This works at **every** surviving mark. At a fixed layout
the first high is at the same address for all inputs, however
many inert positions precede the bank. No intermediate intervention
is part of the program.

## Wider scope

[Dual.result](../../../Rule30/LampStopBankDual.lean) handles any
two successive commands of a two-counter program from a live
state, using the two initially supplied banks. A static same-axis
condition lets [Single.result](../../../Rule30/LampStopBankDualSingle.lean)
drop the second bank. [Dual.cause](../../../Rule30/LampStopBankDualCause.lean)
proves reversal of the high bit for every raw survivor. Whether a
program branches differently on that bit depends on its instruction
table. An auxiliary projected bitmap is meaningful as a first-step
decrement output only when the actual command is a decrement.
[Dual.Axis.result](../../../Rule30/LampStopBankDualAxis.lean)
needs only one bitmap per counter, with independent lengths and inert
positions. [Octave](OCTAVE.md) handles three instructions from two
ordinary binary words. Routing generated data through an unbounded
succession of commands remains open.

## Replay

The shipped native replay checks the moving samples, intermediate
storage, final adjacent pair and one-cell input to the downstream
detector. The stationary all-time result comes from Lean. Pass
`--alarm` for a much longer run that also samples the detector at
the predicted tick and its two neighbors.

```sh
make orbit_fast hidden_tile_pin
python -m research.general.lamp_stop.bank_decrement 1
python -m research.general.lamp_stop.bank_decrement 2
python -m research.general.lamp_stop.bank_decrement 2 --before 1 --width 5 --erase 1
python -m unittest discover -s tests/python/general -p test_lamp_stop_bank_dual.py
```

With m = 4 the diagnostic clears the same generated bit at tick
16,838 and site 2,469,191. The two raw cells in spatial order
show H before L. A low detector input means a future match.

| X | Initial bits | Survivors | Stored H at tick 169,472 | Pair at tick 190,619 | Detector input at tick 217,866 | Stationary match |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 1100 | 1000 | 1 | 10 | 0 | 16,525,716 |
| 1, diagnostic | 1100 | First bit cleared | 0 | 00 | 1 | Never |
| 2 | 1111 | 1010 | 0 | 00 | 1 | Never |
| 2, diagnostic | 1111 | First bit cleared | 1 | 10 | 0 | 16,525,716 |

The third replay pads a five-position bank with one leading blank
and clears its second survivor at tick 143,894. Its ordinary and
edited samples also give opposite detector inputs.
