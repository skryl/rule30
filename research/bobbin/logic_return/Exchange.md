# Two programs that select each other's next instruction

The original five-rule source now adds two independently encoded
binary numbers. Each input program knows just one number. On each
column, the left program sends its input bit. The right program uses
that bit, its own bit and a saved carry to choose its next carry and
send the sum bit back. The reply determines a pending write in the
left program.

For any two inputs of the same bit width n, the whole high-residue
queue reaches **any chosen unary continuation on the ordinary sum**
after 41n + 6 sweeps. The continuation can run another program.
[Lean verifies the arithmetic and handoff](../../../Rule30/BobbinLogicReturnRaceAdder.lean)
on the original binary source orbit.

These are finite programs. They contain alternatives for the messages
that could arrive. Their size grows exponentially with the bit width.
An unbounded controller would have to generate its own future instructions.
This construction does not prove universality or provide a Rule 30 alarm.

## Try the carry

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_adder --width 2 --a 3 --b 1 --mask 16
python -m research.bobbin.logic_return.bobbin_logic_return_adder --width 2 --a 3 --b 2 --mask 16
python -m unittest tests.python.bobbin.test_bobbin_logic_return_adder
lake build Rule30.BobbinLogicReturnRaceAdder
```

The example continuation tests the sum modulo five. Each bit of the
mask selects a remainder that should drain the queue. Mask 16 accepts
remainder 4. Every rejected input grows without bound.

| Width | Inputs | Register | Mask | Binary commands | Outcome |
|---:|---|---:|---:|---:|---|
| 1 | 1 + 1 | 2 | 4 | 14,896,762,164 | No highs |
| 2 | 3 + 1 | 4 | 16 | 634,870,407,696,244 | No highs |
| 2 | 3 + 2 | 5 | 16 | 636,551,760,590,409 | Growing |
| 3 | 7 + 1 | 8 | 8 | 27,816,659,242,954,912,034 | No highs |

The [binary replay](bobbin_logic_return_adder.py) shares repeated
strings, applies the five ordinary appendants and checks the resulting
register and verdict. The counts include 21 sweeps after handoff for
the mask test. Once no highs remain, any remaining zeros drain.

## How a message changes the receiving program

The [timer race](Race.md) supplied five letter codes. Each delivers
one specific letter at phases 44444 and disappears at phases 31430.
A [second alphabet](../../../Rule30/BobbinLogicReturnRaceDual.lean)
reverses the choice. Encode one program with the first set and
another with the second set, then concatenate the two. On 44444 only
the first program survives. On 31430 only the second survives.

An extra inverse sweep before or after these five phases lets a
[signal cross the queue in either direction](../../../Rule30/BobbinLogicReturnRaceExchange.lean).
A low signal leaves all six entering and exiting phases at 4.
A high signal takes the sequence 431430 to 314304. The output of
each sweep is the input of the next, with a final return to 4.
Whichever program sends, the other program contains both alternatives.
All six sweeps run on the original queue.

## The addition loop

The bit lists are supplied least significant first. In one column let
a and b be the two private operand bits and c the current carry.
After the request, the right program selects the sum bit
d = (a + b + c) mod 2 and the next carry floor((a + b + c) / 2).
The second six-sweep signal returns d to the left and selects a
pending instruction to write d. The right program now holds the
next column with the selected carry.

After all n columns, the rightmost register contains the final carry.
The pending writes execute in reverse order. Each takes 29 sweeps and
changes x to 2x + d by [doubling every unit](../../../Rule30/BobbinLogicReturnRaceSlot.lean)
and [emitting the selected extra unit](../../../Rule30/BobbinLogicReturnRaceMerge.lean).
This order starts with the most significant part of the answer.
For 3 + 1, both replies are zero and the final carry is one.
The pending writes take the register from 1 to 2 to 4.
Six more sweeps deliver that value to the [unary program](../../forward_loom_bobbin/scale/README.md).

## General two-way scripts

A separate [instruction semantics](../../../Rule30/BobbinLogicReturnRaceScript.lean)
also uses this register in the middle of two simultaneous programs.
Each 29-sweep interval can be quiet or contain one write. A listening
program has two independent successors and chooses according to whether
the other program wrote. The two streams may alternate which one
writes. A quiet interval preserves the register. A write appends one
binary digit by the same doubling operation. The proof excludes
simultaneous writes.

Both programs can finish with arbitrary successor words. With a
[unary handoff](../../../Rule30/BobbinLogicReturnRaceScriptResult.lean)
the entire transcript becomes a live register for the next program.
