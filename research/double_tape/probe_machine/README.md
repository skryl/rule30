# Live samples drive paired subtractions

The [recurring probe](../probe/README.md) can issue two physical
subtractions. Its first command is a Boolean function of two isolated
switches. Each later command uses a new reading of the evolving row. The
second written borrow disables the next probe for one visit. These results
hold on one uninterrupted Rule 30 orbit.

The proofs are in
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe` and its
`Stream` namespace. Import `Rule30.DoubleTapeProbeMachine`.

## Arithmetic

Each register has an amount X and k+1 low base-four digits, with
X < 4^(k+1). Two extra leading zeros give the modulus M = 4^(k+3).
The [stationary debit](../three_cycle/README.md) subtracts one if
the probe bit b is true. The written borrow h on physical site 78
then controls the second debit, whose modulus is N. The second
written borrow is z.

```text
X' + b = X + M h       h = b and X = 0
Y' + h = Y + N z       z = h and Y = 0
X' + M Y' + b = X + M Y + M N z
```

`Register.send` proves the per-register update including the launch
bit and the full written value. `Registers.Trace.launch` reads the
second command directly from site 78 at 612 ticks before the end of
the first debit. `Registers.Trace.balance` proves the joint equation.
The first arithmetic input is the actual returned trit after one to
four probe cards. Four cards select AND. The two switches occupy
sites 10 and 211, by `Stream.input.switch`. Their lower tape is common.

Every new pair receives fresh operands from the tape. At each pair
boundary site −2 is the complement of the previous joint borrow. After a
delimiter of 404(3m+1) ticks, measure sites 11, 12, 13 another nine ticks
later. The actual bit at site 11 two ticks after this measurement is

```text
b = (not previous borrow) and site11 and (site12 or site13)
```

`Stream.Node.feedback` proves the reading, both physical arithmetic
traces and the next boundary condition at every turn. The width can
grow without bound between turns. `Stream.Node.opening` guarantees an
open probe at least once in any two consecutive iterations. An ultimately
periodic series of operands has an ultimately periodic left exterior and
the initial right exterior is blank after site 211.

## Detecting a joint borrow

A debit of width parameter k costs
7153 + 142208 max(0, ceil((8k − 381)/12928)) ticks. Let T be the sum
of the two debit costs. A fixed m with T+1616 ≤ 1212m for each pair
suffices for one [all-tick detector](../three_signal/README.md).
Its width is 404(3m+1)+2, ending at site −1. At the first pair
`Stream.input.first_and` proves the first possible hit is at 1616+T
ticks and occurs exactly if both switches are on and both amounts
are zero. Each subsequent interval takes 404(3m+2)+T ticks.
`Stream.input.exact` recognizes all and only boundaries with a true
joint borrow, starting at the initial row. The duration bound is used
only for the detector.

For up to 48 low digits per amount, m=14 suffices. The first AND
boundary is 15922, the next is 48004, and the detector is 17374 sites
wide. For each fixed size there is one detector independent of the
operands, the switches and the number of pairs.

## Independent raw replay

```sh
lake build Rule30.DoubleTapeProbeMachine
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_probe_machine.py
python3 -m research double_tape_probe_machine 0 0 0 0 0 0
python3 -m research double_tape_probe_machine 1 0 0 0 0 0
```

The two example inputs have zero amounts at both pairs and differ
only at site 10. Both hold the first pair, write the same values and
return the same open trit. Their second samples differ. In the first
run the second pair changes both amounts to 63 and fires the detector
at tick 48004. In the second run both remain zero and no detector
fires through 48004. This specific later divergence is a direct
finite-cone computation. The general recurrence and detector
conditions above are proved in Lean. The replay checks both trit
observations, every physical written digit, both packet routes and
the complete stationary detector.

This mechanism feeds the live borrow and the evolving exterior
into the next decisions. It leaves open how to reuse both written
unbounded amounts as the next pair of operands.
