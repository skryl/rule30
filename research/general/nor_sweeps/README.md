# NOR writes and repeated reads on a one-site seed

Start with a single 1 at the origin and zeros elsewhere. Pick any
finite number of addresses, reads per address, and minimum delay
from a write to a read. The **same ordinary orbit** contains episodes
with all those properties.

* A NOR gate replaces a raw 1 with 0 at the address.
* Each selected read there sees the written 0 as a command. A different
  NOR gate combines it with 0 and produces 1. Between those reads a
  command 1 produces 0 at the same output address.
* Changing only the original writer's output in a diagnostic copy
  changes every selected sensitive read to 1 and its answer to 0.
  The reader's other input and its marker stay correct.
* The addresses may be scheduled from left to right. Each episode
  works even after arbitrary changes confined to preceding addresses
  and the cells to their left. This gives independent causal tests.

The addresses and times are selected by the observer. The orbit does
not choose a destination according to a simulated program. The result
does not preserve earlier addresses against all later interventions.
It gives serial access in one order, without a simulated tape or a
fixed alarm.

## A short example

Run `python -m research nor_sweep --history 01`. Use coordinates moving right,
so address $j$ at tick $t$ is the physical site $j+t$. At $j=-8008$
the example checks the following portion of the unedited orbit.

| Tick | Operation | Output tick | Output address | Bit |
| --- | --- | --- | --- | --- |
| 4004 | NOR(1,0) | 4005 | $j$ | 0 |
| 4009 | NOR(0,0) | 4010 | $j-1$ | 1 |
| 4012 | NOR(1,0) | 4013 | $j-1$ | 0 |
| 4037 | NOR(0,0) | 4038 | $j-1$ | 1 |

All eight states of the three-cell reader at 4009 return at 4037
with the actual right boundary. Flipping the result at 4005 changes
both answers at 4010 and 4038. The program checks these facts by
direct evolution. This small example uses local NOR gates. The
general existence proof below uses a much larger set of sweeps.

Run the six tests with
`python -m unittest discover -s tests -p 'test_nor_sweep.py'`.

## Why there are so many sweeps

Write $L_i(t)$ for physical site $i-t$ and $R_j(t)$ for site $j+t$.
Rule 30 gives

$$
L_i(t+1) = L_{i-2}(t) \oplus (L_{i-1}(t) \lor L_i(t)).
$$

At tap $b_i$ of the [counter](../counter/README.md) the trace flips after
$2^i$ ticks. Its left neighbor stays low. Once the tap has been high,
the right neighbor stays high. The next two sites form a command
$c$ and an operand $a$ satisfying

$$
c(t+1) = \neg L_{b_i}(t), \qquad
a(t+1) = \neg(c(t) \lor a(t)).
$$

At $t=s+\lfloor b_i/2\rfloor+1$ the command occupies right-moving
address $j=(b_i\bmod 2)-2s$. The actual three cells at $j-1,j,j+1$
are $1,c,a$. The answer arrives at $j-1$ on the next tick and becomes
the operand of the following gate at $j-2$. Each sweep covers an
infinite half-line after its warmup.

An infinite subsequence of taps has one parity. Fix those sweeps.
For any finite desired history of commands, arbitrarily far left
addresses exhibit exactly that history across those sweeps. Choosing
whether to add $2^i$ to $s$ sets command $i$ without disturbing any
earlier command. This freedom concerns histories **across** sweeps.
It does not give arbitrary spatial programs within one sweep.

## Why the interface returns

Choose a block wide enough for a gate and any specified finite
continuation. At each visit record the table taking every possible
block state to its state at a common final tick, with the actual
right context from that visit. If two tables agree, every block
state returns unchanged between those visits. Indeed the states
have identical futures to the right of the block. The rightmost
difference of two distinct rows there would persist.

On successive pairs of sweeps choose a low command followed by a
high one. If a low command has high operand, the preceding gate had
two low inputs. This gives one of two nearby addresses where the
first answer is high. A finite pigeonhole argument selects as many
pairs as needed with the same address and the same two return tables.
The resulting local return allows two independently altered inputs
and preserves the setup for any specified finite continuation.

## How a writer supplies the command

A difference at $j$ persists if all higher addresses agree. The
difference at $j-1$ then toggles exactly when $j+1$ is low. To use
the written bit without changing a future marker, the number of
these toggles must be even.

Within 56 ticks from $s$, four types of actual NOR writes are
available at $j$ for every $s\ge168$. Choose the result and the
accumulated toggle parity independently. This follows from a
kernel-checked table on eight residues and two address parities.
The first 116 left-moving bits already repeat after eight ticks at
tick 168. Choose the write of 0 with the parity of the intended
read. A change at that writer reaches the reader with its marker
intact. The return table now propagates the same effect through
all chosen visits.

Each episode may be postponed by a sufficiently large period of
the right-moving finite strip. Choose addresses at least two cells
apart and schedule them in increasing order. An earlier intervention
has no effect at higher addresses, including the next gate's marker.
The period used for scheduling grows very quickly.

## Lean statements

| File in Rule30 | Main results in Rule30.NorSweep |
| --- | --- |
| [NorSweep](../../../Rule30/NorSweep.lean) | `gate`, `physical`, `transfer` |
| [NorHistory](../../../Rule30/NorHistory.lean) | `Family.cover`, `Family.realizes`, `Family.alternations` |
| [BlockReturn](../../../Rule30/BlockReturn.lean) | `Rule30.BlockReturn.returns` |
| [NorRecurrence](../../../Rule30/NorRecurrence.lean) | `Family.recurs`, `Schedule.revisit` |
| [NorRead](../../../Rule30/NorRead.lean) | `Schedule.alternates`, `Schedule.two_edits`, `Prepared.execute` |
| [NorWrite](../../../Rule30/NorWrite.lean) | `Schedule.used`, `Schedule.persistent` for an edited reader output |
| [NorSource](../../../Rule30/NorSource.lean) | `source` for the four kinds of actual writer |
| [NorCause](../../../Rule30/NorCause.lean) | `causal`, `Schedule.reuse`, `coverage` |
| [NorBank](../../../Rule30/NorBank.lean) | `banks`, `Slot.works`, `Slot.postpone` |
