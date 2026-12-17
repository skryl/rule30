# One pulse identifies both counters and the next label

For any finite two-counter program, one input installation and one
fixed 202-site detector give a single pulse whose **date encodes the
complete next configuration**. For a program of m labels, write
R = 6m+1. The pulse for next label q, counters X,Y and exponent k
is at tick

```
190098 × (R × 2^X × 3^Y × 5^k + q).
```

The labels are numbered from zero. Divide by 190098 and then by R.
The remainder of the second division is q. The exponents in the
quotient give X, Y and k. Each DECJZ consumes one extra factor of 5,
including its zero exit. A halt reports the unchanged configuration.

The incoming configuration can be arbitrary. The installer takes
unary fields for the current label, X, Y and k. It computes the
current magnitude N = 2^X 3^Y 5^k, reads the current instruction
and supplies both possible dates to a [physical selector](../expand_signal/README.md).
The actual register chooses between them. It also returns the
selected bit to site 1 for use by an arbitrary following command strip.

This is one instruction per installation. A receiver that recovers
the configuration uses time and arithmetic. Autonomously converting
the pulse into a new strip for the following instruction remains open.
This pulse is a data record, so even an instruction that continues
can produce a pulse. [A separate halt signal](../expand_signal_halt/README.md)
on the same orbit now distinguishes the halting exits.

## Reproduce

```sh
lake build Rule30.TwoExpandSignalRecord
python -m unittest tests.python.two.test_two_expand_signal_record
python -m research two_expand_signal_record decY 0 1
python -m research two_expand_signal_record decX 1 0
```

The example table has three labels. The first instruction takes
the nonzero exit to label 1 or the zero exit to label 2. Both
destinations halt. The two commands above give the same output.

| First instruction | Input X,Y | Pulse tick | Site 1 at return | Next label | Next X,Y |
| --- | --- | ---: | ---: | ---: | --- |
| DECJZ X | 1,0 | 18,249,408 | 1 | 1 | 0,0 |
| DECJZ Y | 0,1 | 18,249,408 | 1 | 1 | 0,0 |
| DECJZ X | 0,1 | 54,558,126 | 0 | 2 | 0,1 |
| DECJZ Y | 0,0 | 18,439,506 | 0 | 2 | 0,0 |

## Timing and handoff

Let W = RN and let u and v be the nonzero and zero labels. For
an increment, u is the sole destination. The two dates are A and B
in units of 177 × 179 ticks.

| Instruction | A | B | Repeated prefix |
| --- | --- | --- | --- |
| DECJZ X | 15W + 6u | 30W + 6v | F |
| DECJZ Y | 10W + 6u | 30W + 6v | SFS |
| INC X | 3N | 12W + 6u | S |
| INC Y | 3N | 18W + 6u | S |
| Halt at q | 3N | 6W + 6q | S |

Take the first 179A−1 letters of the periodic prefix, then one flip.
The 6u offset leaves both divisibility tests unchanged. R is odd
and coprime to 3. Thus the physical register is high precisely for
a nonzero decrement. The other instructions always take the late
date. The bounds on the labels give B ≥ A+2 for all positive N.

After the prefix, run a flip, 177(B−A−1) holds, 179 flips and one
hold. Exactly one of the two possible dates fires. At tick
177 × 179 × B + 356 the register again contains the physical choice.
Any continuation may start then. The return date depends only on
the common layout. The [one-cell switch](../../../Rule30/TwoExpandSignalEdit.lean)
also applies here, since the layout is an instance of `Signal.program`.
On a forced early exit of a zero decrement the alternate slot
need not denote a valid integer register update.

Two other interfaces use the same register.

* [Signal.first](../../../Rule30/TwoExpandSignalMinsky.lean) emits the elapsed
  time 190098 × (new N − N) for a whole source instruction.
* [Signal.arrive](../../../Rule30/TwoExpandSignalMinsky.lean) gives the
  corresponding return and actual next label from the live bit.

## Checked statements

In namespace `Rule30.Two.Expand.Signal.Key` use these proofs.

* [verdict, report and size](../../../Rule30/TwoExpandSignalKey.lean) verify
  both phase tests, the selected tick and the common duration.
* [encoded, read and inject](../../../Rule30/TwoExpandSignalState.lean) prove
  the arithmetic and distinguish any two different configurations
  or exponents.
* [installed and unique](../../../Rule30/TwoExpandSignalRecord.lean) cover
  all ticks of the ordinary binary row with fixed period-816 and
  zero tails. `handoff` gives both the exact detector history before
  return and the restored interface to the following commands.

## Independent checks

`replay` carries the 13-bit return word between commands. Each
transition is computed by direct Rule 30 updates and cached by the
incoming word and 384-site western prefix. `compressed` additionally
skips complete silent cycles with an identical 13-bit word at the
identical command phase. The tests compare both methods on moderate
operands, then exercise the latter with X up to 400, Y up to 700 and
k = 133. These large cases use the compressed interface. They do not
materialize the exponentially long row.

[The C++ checker](../../../tests/native/expand_replay.cpp) constructs an entire
initial light cone, then updates every tick without restarting.
For a smaller expanding event including shutdown and 34 more ticks,
run

```sh
g++ -std=c++17 -O3 tests/native/expand_replay.cpp -o /tmp/expand_replay
python -c 'from research.two.expand_signal import two_expand_signal as s; print(s.program("even", 2))' | /tmp/expand_replay
```

This checks 380,765 ticks and reports 190098. Supplying a tick as
the checker's one argument flips site −3 at that tick. The direct
cone's runtime grows quadratically with the observation length.
