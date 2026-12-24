# A remote control followed by one conditional write per tick

Two finite Rule 30 installations can differ at just one input cell and
send its effect arbitrarily far through the register. At the first
crossing of any chosen distance, a prepared strip can apply any finite
sequence of conditional writes. It costs **two initial cells per new
instruction**. The entire path and strip recur indefinitely.

## From two counts to one physical pin

[Fixed.unbounded_reach](../../../Rule30/BobbinLogicTailPrimeEpochSwitchReach.lean)
compares the [arithmetic registers](PrimeSwitchOperand.md) loaded with
adjacent counts `2h` and `2h+1`. At each higher logical rank `m` there
is a phase that repeats every `2^m` samples. The two higher natural values
agree at this phase. One then holds its value while the other changes
it. On each return the common value has grown by one.

These two loads can differ in many physical cells. Change them one at
a time, in order. Since there are only finitely many neighboring pairs,
one fixed pair must distinguish hold and flip at unboundedly many ranks.
[Fixed.sensitive](../../../Rule30/BobbinLogicTailPrimeEpochSwitchSensitive.lean)
proves this existence statement. It does not give the index of a
particular pin that works at every distance. The intermediate loads need
not encode the original adjacent counts.

[Fixed.one_pin](../../../Rule30/BobbinLogicTailPrimeEpochSwitchPin.lean)
gives recurring conditional writes at those distant ranks even with an
arbitrary common suffix starting at the target. The old and new values
are read at command boundaries. The result below uses **all** ticks.

## The first crossing

Payload ray `j` is the cell at site `t−37−j` at tick `t`. For a chosen
bound beyond the pin, let `s` be the first tick of a difference at
or beyond that bound. Select the greatest differing ray `r` then. A
single tick advances at most two rays, so `r` equals the bound or the
bound plus one. [Fixed.arrivals](../../../Rule30/BobbinLogicTailPrimeEpochSwitchArrival.lean)
and [WriteChain.landing](../../../Rule30/BobbinLogicTailPrimeEpochSwitchLanding.lean)
give a [causal path](PrimeSwitchLink.md) from the pin to this write.

Altering only the common initial suffix beyond `r` preserves that path.
At tick `s` all rays beyond `r` still agree between the two runs.
At tick `s+i` they agree beyond `r+2i`. A finite program can therefore
supply both runs with the same operands, including at the very next tick.

## The instruction strip

At tick `s+i`, let `q = r+2i`. The three physical cells used are

| Ray | Current value |
| ---: | :--- |
| q | live control C |
| q+1 | selector X |
| q+2 | encoded data Y XOR X |

One ordinary Rule 30 tick gives ray `q+2` the bit
`Y XOR (C AND NOT X)`. That physical output serves as the next control.
With all selectors low, every additional write extends the same causal
path. A high selector deliberately erases the previous control.

The [loader](../../../Rule30/BobbinLogicTailPrimeEpochSwitchFlightData.lean)
sets initial bits in increasing ray order. Each bit's future value equals
its initial bit XOR a mask fixed by earlier rays. The loader computes
that mask on a reference input. It can require substantial simulation.
The operand pairs are literal **at use**, with Y represented as Y XOR X.
Their initial representation is encoded. No live pin choice is passed
to the loader. [Flight.commands](../../../Rule30/BobbinLogicTailPrimeEpochSwitchFlightLoad.lean)
proves that the same strip works for both choices and for any later
suffix. Compare the [literal tape](PrimeSwitchMarkerTape.md), which
instead restores all unread inputs with very large variable spacing.

For `n` instructions the finite prefix ends at payload ray `r+2n`. One
sufficient repetition period is `12 × 2^(38+r+2n)` ticks in the frame
moving east. [Flight.sessionReady](../../../Rule30/BobbinLogicTailPrimeEpochSwitchFlightReturn.lean)
recovers the incoming path and every instruction. At each repetition,
[Flight.arbitrary](../../../Rule30/BobbinLogicTailPrimeEpochSwitchFlightResult.lean)
proves the entire conditional computation for every input choice.

The fixed pin pair supplies all distances. Different programs generally
change the initial suffix beyond the selected distance. This is a
one-bit computation on an initially prepared finite instruction stream.
The repetition restores the old inputs. It does not carry a modified
word into the next repetition, branch on a full unbounded register, or
supply a halt signal.

## Independent checks

The [arithmetic regression](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_reach.py)
uses the native moving-prefix runner at five higher ranks and three
returns per rank. The [strip regression](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_flight.py)
compares the moving prefix at every tick with an independent stationary
light cone. It checks all two-instruction programs, a 16-write active
chain and deliberate resets. The finite example uses a chosen pin and a
finite search limit. For the default pair, pin 13 first reaches or
crosses the threshold 128 at tick 98 on ray 129. Sixteen more active
instructions give a path of 82 writes ending on ray 161 at tick 114.
This finite example alone does not establish the universal distance
quantifier or the repetition period.

```sh
make orbit_fast
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_flight
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_reach
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_flight
```
