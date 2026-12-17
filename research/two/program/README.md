# Programmable exits for a two-counter machine

[TwoProgramInput](../../../Rule30/TwoProgramInput.lean) supplies a single binary
encoder and one literal halt word for every finite table in the following
family. The instruction set is the ordinary
[two-counter machine](../../../Rule30/TwoMachine.lean). Each test decrements on
the positive branch and leaves zero alone on the other branch.

A table of size *m* has an arbitrary successor function on its phases
and three independent bits L, E, G per phase. Starting in phase *q*,
execute the following instructions.

| Label | Instruction | Positive exit | Zero exit |
| --- | --- | --- | --- |
| x(q) | test X | y(q) | check(q) |
| y(q) | test Y | x(next(q)) | stop if G, else growY |
| check(q) | test Y | stop if L, else growX | stop if E, else growX |
| growX | increment X and repeat | | |
| growY | increment Y and repeat | | |
| stop | halt | | |

The table need not start on its cycle. For example,
[`two_program.EXAMPLE`](two_program.py) has successors 1, 2, 1 and
accepts equality, strict less and strict greater in phases 0, 1 and 2
respectively.

```
python -m research two_program 3 5
python -m research two_program 2 1
lake build Rule30.TwoProgramObserver
python -m unittest discover -s tests -p 'test_two_program.py'
```

For (3,5) the phases are 0, 1, 2, 1. At tick 1728 the registers are
(0,2). The last Y instruction consumes one unit and the literal halt word
appears at tick 1787. For (2,1), the machine instead enters growY at tick
1019 with both registers zero.

## What the cells do

The [physical layout](../../double/live_route/README.md) pairs the X stream with
three program bits per depth. Generating this stream uses X and the
table only. Generating the other stream uses Y alone. Neither generator
asks which test wins. The common finite patch has an alternating left
tail and a blank right tail. The initial positive half-line may also
carry arbitrary payload data.

* At a pair boundary, site −121 is the current X zero flag.
* At tick 57 within the pair, site −2 is the current Y zero flag.
* Two positive results restore the **entire left layout** of the
  remaining registers with the next phase after 576 ticks.
* The terminal comparison reaches sites −126 through 2 at offset
  59, 251 or 443 according to the two tests. The last 128 bits of
  this window agree in all three cases. A low at site −126 completes
  the halt word. A high there starts the relevant growth loop.

[TwoProgramStep](../../../Rule30/TwoProgramStep.lean) proves positive duration,
a related next row and silence at every intervening tick for each
individual instruction. The branch proofs include both infinite growth
exits. [TwoProgramObserver](../../../Rule30/TwoProgramObserver.lean) proves an
observer can follow the instruction **kind** using the three sites
above, retaining neither the phase index nor the table. The Python replay
also checks the full word on every tick, including after a stop.

## Scope

The binary input has unary fields (ones followed by zero) for *m*−1 and
the initial phase. Each of the *m* records has a unary successor and
three literal bits L, E, G. The remaining fields are unary X and Y, a
zero sign bit and the right payload in little-endian binary. The input
proof recovers every table on `Fin m` for positive *m*.

The theorem `Two.Program.classification` gives an exact limit. On inputs
(*i*,*j*) the test phase is next iterated min(*i*,*j*) times from *q*.
It halts exactly when that phase accepts the order of the inputs. Every
such machine has a decidable halting problem. The outstanding step for
universality is to feed a computed branch back into another unrestricted
round of counter updates, with a new valid layout on each branch.
