# A moving counter bit directly controls two Rule 30 gates

Pick a nonnegative phase b, a geometric countdown n and a digit k.
They are independent. At the opening of each instruction i ≤ n the
two readings are **(b+i) mod 2^(k+1)** and **n−i**. The last raw
digit of the incrementing register is the selector of a stationary
multiplexer and the control of a moving controlled-NOT gate.

Changing b to b+2^k changes one cell in the entire initial row.
It reverses the first stationary result, and every moving CNOT
gets the opposite control. No intervention occurs during the run.

## Installation

A ray j means the physical site j+t at tick t. Use P = 129280 ticks.
Choose a signed operation and a two-bit operand. Start with the
[stationary gate](../rhythm/README.md) at 175 and the corresponding
[signed board](../geometric/README.md) on rays 184 and above,
without its countdown marker.

* r[d] is the rightmost ray that differs after P·2^d ticks of this
  reference orbit. [Generator](../../../Rule30/DoubleTapeSocket.lean) proves
  existence for all d. The rays strictly decrease from below 184.
* Save the reference at tick P·b from ray j = r[k] upward. Set the
  bit just below j to the complement of the bit at j+1. Install
  the stationary gate at j−10. Its selector is at j.
* Clear the endpoint 5521+116352·n. The initial row is periodic
  outside a finite interval.

[Generator.load](../../../Rule30/DoubleTapeSocketRun.lean) gives every desired
assignment to the k+1 raw cells. The phase b can be recovered from
these cells by a triangular inverse, even when the bits differ from
ordinary binary notation. At each tick P·i through P·n the same rays
decode b+i modulo 2^(k+1). Choosing the width large enough avoids
wraparound through zero.

The signed operand reads its initial value at P·i+24. Ray 200 at
P·i+5911 reports i=n. At P·i+5922 the operand holds on positive counts
and receives the selected unit change modulo four on zero.

## Physical reads and writes

At tick 5, physical site j−2 holds the XOR of the initial bits at j
and j+1. [Generator.switch](../../../Rule30/DoubleTapeSocketBoard.lean)
isolates the effect of the bit at j. The stationary gate continues to
compute a multiplexer every eleven ticks with recurring feedback.

For the moving gate, write A, B, C, D for the four cells on rays
j−1 through j+2, in that order. There is one offset δ in the first
block of length L = P·2^k where C and D are both zero. If they were
never zero together, B would flip on every tick of an even block and
come back unchanged. The defining rightmost difference says that B
has flipped. All the rays above B repeat every L ticks.

At each tick L·m+δ before P·n+5910, the following tick sends

    (A, B)  ↦  (A XOR B, B).

The control alternates, so the gate alternately holds and flips the
target. The intervening ticks still evolve by Rule 30.
[Generator.train](../../../Rule30/DoubleTapeSocketTrain.lean) proves the same
timing for every n and all four initial assignments to the two cells
at j−1 and j. To set any pair of inputs at any one pulse, choose B's
initial value first and A's second. A change to either initial bit
persists on its ray with all higher rays unaffected. The clock,
stationary gate and signed operation survive both choices.

## Beyond the first zero

On the marked board, let D = 5523+116352·n−(j−10) and T = 1111·2^D.
[Generator.epochs](../../../Rule30/DoubleTapeSocketEpoch.lean) proves the
following properties of the same infinite orbit.

* Every T ticks the entire moving region from ray j−10 upward
  restarts. Each countdown, zero write and moving gate repeats. The
  stationary multiplexer starts another evaluation at the same tick.
* There is a fixed decreasing sequence of new rays below j−10. Read
  the first w at m·T+u, for any fixed phase u. They decode m mod 2^w,
  including at u = P·n+5911, the raw zero pulse.
* Every new digit d drives a CNOT at one common offset per T·2^d
  block forever. The adjacent storage bit is its target.

This clock bounds a return and can be enormous. The upper instructions
restart with the original operand. A branch carrying an arbitrary new
state into the next countdown still needs a construction.

## Replay

```sh
lake build Rule30.DoubleTapeSocketEpoch
python3 -B -m unittest discover -s tests -p 'test_double_tape_socket.py' -v
python3 -B -m research double_tape_socket 1 5 3 --operand 2 --through 1
python3 -B -m research double_tape_socket 8 5 3 --operand 2
```

The example uses rays 183, 182, 180, 177. The first two raw readings
are 0110 and 1100, decoding to 5 and 6. The longer countdown produces
CNOTs on ticks 1 and 1034241 with controls 1 then 0.

The [Python implementation](double_tape_socket.py) uses exact moving
strips with 101-tick stock returns for phase loads and pulse checks.
The optional full replay samples the entire light cone independently.
The tests cover every four-bit assignment, all CNOT inputs and all
signed operands. The long direct check uses orbit_fast when available.
The epoch recurrence is proved in Lean.
