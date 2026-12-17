# One stored bit changes four later gates

On one stationary [Rule 30 program](../command/README.md), the first joint
answer is written into the growing register. The flag resets. The
data at site 7 later recovers the answer. That bit controls a new gate
and the new answer is written farther out. **This happens four times
in the same run.** A separate copy with just one site cleared at tick
7616 reverses all four recovered data bits, all four subsequent
answers and the detector outcome for the first cycle.

Lean verifies all four ordinary two-bit inputs, the single altered
trajectory, and four local tests of the individual transfers. The
program repeats every 78880 ticks on one fixed pair of ultimately
periodic backgrounds. The four specific recoveries are a first-cycle
result. Unbounded recovery on the continuing run is open.

## Replay

```sh
python3 -m research quad_command_relay 11
python3 -m research quad_command_relay 11 --alter
python3 -m research quad_command_relay 10 --cycles 2
python3 -m research quad_command_relay --check
```

Use bits p, q in that order, the data word
`38548446007904456 + p + 2*q`, and a true initial flag. The 290
instructions are `CODES` in [the replay](quad_command_relay.py). As
in the [shorter program](../command_pair/README.md), ordinary inputs differ
only at sites 7 and 8. The rightmost one starts at site 62. All
remaining sites to its right start blank.

The gate at site 1 reads p at tick 8 and q at tick 552. At tick 1088
sites 1081 and 537 contain p and q. The first joint answer at site 1
is A = p NAND q at tick 5992. Put B = p → q and C = q → p.

## The ordinary chain

The record is one bit at the indicated site. After each source, a set
instruction resets the flag to one. The data at site 7 later holds the
old answer, which the gate copies to site 1 eight ticks later. A run
of keep and invert commands delivers it as the flag of the receiving
implication. The partner in the table is the data at site 7 eight
ticks before that gate's answer. Each answer is the next source.

| Source tick | Record tick | Site | Record | Site 7 reload | Recovered | Partner | Next answer |
| ---: | ---: | ---: | --- | ---: | --- | --- | --- |
| 5992 | 7616 | 1625 | ¬A | 15776 | A | ¬p | B at 20136 |
| 20136 | 22304 | 2169 | ¬B | 33728 | B | ¬p | A at 37816 |
| 37816 | 40256 | 2441 | A | 51408 | A | ¬q | C at 57400 |
| 57400 | 60384 | 2985 | C | 75072 | C | ¬q | A at 78072 |

The 40-site detector at sites −33 through 6 watches erase with a zero
flag. It reports during this cycle exactly at tick 78336 on input 11.

## A single change with effects through the entire chain

Start a second copy on input 11. At tick 7616 set **only site 1625**
from one to zero. Use ordinary Rule 30 at every subsequent tick.
The second, third and fourth record bits also change. All four partner
bits in the table stay zero.

| Observations in table order | Ordinary 11 | One change |
| --- | --- | --- |
| Record bits | 1001 | 0110 |
| Data at site 7 on reload | 0101 | 1010 |
| Site 1 eight ticks after each reload | 0101 | 1010 |
| Following answers at site 1 | 1010 | 0101 |
| Detector before tick 78880 | 78336 | Silent |

## Testing individual records

A separate experiment for each link starts from the ordinary input
giving a zero source answer. In order those inputs are 11, 10, 11,
01. Replace that answer by b and at the record tick store the encoding
of d. For all four choices of b and d, the reset answer is one and the
unmodified record encodes b. The reload data is d. The receiving
partner stays zero and the receiving answer is ¬d.

Consequently a change to just the source reverses the next answer.
A change to just the record also reverses it. Restoring the one record
after changing the source restores the next answer despite the other
differences. That record is the rightmost difference between the two
source choices. These checks concern each specified input and link.
They do not assert that several arbitrary interventions compose.

## What continues

At tick 78880 both copies have the original controller and a true flag.
They keep the whole evolving right register. The rightmost difference
is site 72889 and moves right one site per tick forever. The ordinary
rightmost occupied site after n cycles is 62 + 78880n.

Every cycle of both copies still performs the four site 7 reloads.
Each reload accepts either data value, and its actual result determines
whether the next receiving implication uses its partner. The result
is carried even in a test that sets just site 1 at the reload. The
watch keeps checking the last implication. The proof leaves open
whether subsequent cycles retrieve designated earlier results or
whether the stationary readout is eventually periodic.

## Proof entry points

Import `Rule30.Quad.CommandRelayRepeat`. Under
`Rule30.Quad.Command.Relay` the main results are as follows.

| Theorem | Scope |
| --- | --- |
| `agrees`, `sources`, `launch` | Two varying input sites, two stored inputs and first joint answer |
| `unedited`, `ordinary` | All four transfers and the physical times for each input |
| `intervention`, `sustained`, `contrast` | One isolated archive change and all sixteen observations |
| `localTests` | Both direct effects and the restoration test for each link |
| `ordinaryReport`, `changedReport` | Every tick through the first cycle |
| `growingWord`, `both` | Every cycle, the continuing register and permanent displacement |

The generic transfer arguments are in `Rule30.Quad.Command.Stream`.
For verification, `CommandRelayLiterals` produces candidate integers
for three intermediate rows of each path. `CommandRelayCheckpoint`
proves the equalities from the preceding rows using kernel reduction.
The four `CommandRelayBits` files check each archived bit, reload and
partner this way. A wrong candidate cannot pass its equality proof.
