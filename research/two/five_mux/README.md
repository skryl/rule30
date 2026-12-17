# A physical consumer for the stationary multiplexer

Import `Rule30.TwoFiveMuxSocket`. The interface is in
`Rule30.Two.Feedback.Five.Mux`. This connects the `DoubleTapeRhythm`
and `DoubleTapeSocket` results to the [five-state receiver](../five_receiver/README.md).

## The tape boundary

The stationary mux at site zero has the low-first word 1208 in the
preceding eleven cells. Requiring just this word does not shield an
arbitrary controller. Add two cells on its left. The resulting word
4835 on sites −13 through −1 shields the entire next controller below
−2 and writes 2 in sites −2 and −1. Those two sites are exactly the
required suffix of both the repeating command and the final command
151. This permits an arbitrary number of 11-tick strobes followed by
one 6-tick transfer. The 151 command uses the same last eight cells
as the stationary mux, so the actual write at tick 5 and its inverses
at ticks 4 and 6 all survive the transfer.

`Mux.measured` gives those three writes at every strobe up to and
including the selected index. The last inverse write feeds state 0
for true and state 4 for false into any five-state device.
`Mux.alarm` tests the positive polarity with the ordinary stationary
detector. The device and the selected index determine the left tape
independently of all upper cells.

## Causal intervention

For an arbitrary right input there is a low-to-high transition within
eight possible starting indices (`Mux.opportunities`). End the
controller at the second strobe of any such transition. In the
ordinary run the stationary alarm fires exactly once. In a comparison
run change only the preceding low output, or its inverse in the one
exceptional low-nibble case. The two outputs become high then low and
the alarm never fires. The single change is 12 or 13 ticks before the
device input. `Mux.contrast` proves this for all times. The proof
relies on a 19-cell overlap with the stationary orbit at the preceding
strobe, obtained by recovering the controller backward through its
last full turn.

## Recurring arithmetic in the same row

`Mux.wires` and `Mux.preserved` show that every right-moving ray
at or above the first operand survives forever, including in the
one-write comparison. Choose the upper data from a geometric countdown
and a modular register of arbitrary width k+1. The three initial mux
inputs include the literal register selector. Toggling that single
site both reverses the stationary alarm decision and changes the
register phase by 2^k. The geometric length, zero pulse and signed
update are identical. `Mux.pair_orbits` proves this for every epoch.
At instruction i within each epoch the two register values are
b+i and b+2^k+i modulo 2^(k+1).

A different experiment changes a later *output* of the stationary
mux. `Mux.retained` shows that every subsequent full arithmetic epoch
is then unchanged. The moving arithmetic recurs. The stationary
device consumes one selected output and does not feed a new command
back into those moving rays.

## Checks

```sh
lake build Rule30.TwoFiveMuxSocket
python3 -m unittest discover -s tests -p 'test_two_five_mux.py'
```

The Python replay uses the shorter checked guard of the five-state
receiver. It follows the ordinary cone through 23 ticks past the
alarm date. The tests include both edit phases and directly read the
geometric zero and signed update on the connected socket rows.
