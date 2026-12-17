# A generated bit selects its next operation

One moving state bit can be used as often as desired in an ordinary
Rule 30 run. At each step two generated cells give the alternatives.
The previous state selects the output, which reappears as the state
cell at the next step. **Every instruction takes 280 ticks and moves
75 cells left**, independently of the instruction and state. The
stationary detector tests for 01 at sites 0 and 1 on every tick
including startup.

| Instruction | If state 0 | If state 1 | 30-bit launch word |
|---|---:|---:|---|
| 0 | 0 | 0 | 0x30c935de |
| I | 0 | 1 | 0x2bc7d974 |
| X | 1 | 0 | 0x076035de |
| 1 | 1 | 1 | 0x1a63fc80 |

The state starts at zero. Any finite sequence of these four
instructions works. For example X0 ends at zero and 0X ends at
one. Using I and X gives parity for every input length. Reset and
set can erase any earlier result. Every position can reuse the bit
computed at the preceding position.

## Physical trace

For m instructions take R = 336(m+1) and N = R+5m. For each
0 ≤ i < m put j = 15(N−5i). At tick 56+280i the launch word
occupies sites j−29 through j, low bit first. Its columns 21
and 27 give the two table entries and site j+3 gives the previous
state. At i = m the last state is at 15R+3.

The state is stored in the phase of a moving disturbance relative
to the period-seven clock. State zero has 14 ticks until its local
crossing and state one has 42. The proof checks all eight combinations
of state and instruction on the 19 allowed front prefixes, with the
upper suffix free. Each branch restores an allowed front in time to
reach the selected phase at the next instruction. The eight checks
use no readout or length parameter.

The [fixed cyclic tag scanner](../seven_anchor/README.md)
executes the generated left alternative, right alternative and
state as three ordered one-head instructions, followed eventually by
the next state. The phases are 27 for zero and 42 for one. The
entire sequence, including the final state instruction, executes
after the original tape and before any mark. No source instruction
or Rule 30 cell is modified during the run.

## Installation and readout

The [inverse operation](../seven_torch/README.md) packs the
instructions into the bare ether. Read the list backwards, starting
at r = R. Take 280 predecessors with the initial right bound 15r,
then write the corresponding launch word at 15(r+3)+1. Increase r
by five. After the last repeat take another 56 predecessors and
put the common 38-bit front 0x77c657c1 at 15(N+1)+1. The part to
the right of 15N+53 is ambient. A proof using the independent
left XOR of Rule 30 allows just one undisturbed cell between
disturbances a tick before a launch.

The encoder never evaluates a state transition. All four launch
words use the same rewind schedule. Its support grows linearly
with the number of instructions. This is a finite encoded program
with a regenerated state. It does not supply an infinite independent
program or simulate arbitrary cyclic tag programs.

The left side depends only on m and an output selector from the
same four-row table. Put T = 56+280m+70R+14. At tick T the right
side presents low seven bits 65 or 94 according to the final state.
The left drive uses the ordinary clock for T ticks, six selector
bits (23, 5, 11 or 31 respectively, low bit first), and a zero.
The alternating tail is fixed beyond 6(T+7) cells.

If the selector applied to the final state gives one, the first
stationary report occurs at **T+6**. Otherwise the detector stays
silent forever. The cyclic tag source reaches its mark exactly for
a positive and stays live forever for a negative.

## Replay and verification

```sh
python -m research compass_bell_aperture_seven_twist X0
python -m research compass_bell_aperture_seven_twist 0X
python -m research compass_bell_aperture_seven_twist XIXX --gate X
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_twist.py'
```

The replay checks the actual launch words, states and fixed alarm
using the unmodified orbit. Its phase list is calculated from the
observed physical cells. `Twist.joint` in
`CompassBellApertureSevenTwistControl.lean` proves the full result,
including execution of those instructions on one source run.
`Twist.odd` proves the parity specialization. `Twist.reused` starts
with a supplied bit and passes it through any list of toggles
and identities.
