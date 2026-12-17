# A moving three-state register

A single ordinary Rule 30 row implements an arbitrary finite list of
transformations of a three-element set. The register occupies ten sites.
Its initial value may be chosen **after** compiling the entire controller.
Every command, including one which merges two states, passes its result
to the next command. No edits, external observation or feedback are used
in the execution.

## Raw operations

Read integers with the low physical site first. Let A, B and C denote
Lean states `.first`, `.second` and `.third`. At a cut i the word on
i through i+9 is 49 or 817 for A, 609 for B and 429 for C. The two sites
i+4 and i+2 are the indicators for A and C. C is an unperturbed plate.
All bits beyond the ten-cell register are unrestricted.

| Letter | Sites just below the cut | Integer | A goes to | B goes to | C goes to |
| --- | --- | ---: | --- | --- | --- |
| s | none | 0 | B | A | C |
| c | i−7 through i−1 | 117 | B | C | A |
| m | i−2 through i−1 | 0 | B | C | C |

Each letter consumes 78 ordinary ticks and shifts the register 39 sites
west. In isolation the sites below this letter carry the period-143
plate, with phase 124 at i. `transit` proves all nine transitions. Its
backward mask calculations certify propagation for every upper
continuation. They also certify that the plate at and below i−39 stays
intact strictly before the next contact.

To compose two operations, pull back the lower cells for the later
operation on that intact plate, keeping the earlier key next to its
register. `install` proves equality to the required next row and
`process` iterates this argument. The mask paths use the state for
proofs. The controller itself never takes it as an argument. The
letters are local at contact. Their **initial** representation uses an
inverse Rule 30 calculation, so they need not be isolated bits on the
initial row.

## Timing and alarm

For l raw letters the register starts at 8+2717l. The last letter leaves
it at 8+2678l. A final unprogrammed stretch protects the stationary
alarm while the operations run. A backward wall bound of 32 sites per
tick gives 2678l > 32·78l for l positive. The remaining 5356l ticks
preserve all three states in successive 52-tick steps. The western
command is the same for all lists of the same length. At tick 5434l
the window on sites 4 through 15 is 0x312, 0x612 or 0xad2 for A, B or C.

`time` proves the first literal 0011 at sites −2 through 1 occurs at
**5434l+16** for A and never occurs for B or C. `encoded` supplies fixed
periodic tails, and `lower` and `higher` separate the lower controller
from the ten-site input. The all-time claim uses the full encoding.

`block_spec` implements each of the 27 transformations by four letters.
For a list of h transformations, `observe` locates the two state bits
after each prefix of k instructions at tick 312k, on the actual reporting
orbit. `report` gives the first alarm at **21736h+16** exactly for final
state A. There is no bound on h. This is a finite register. It does not
supply a general unbounded queue or a universal cyclic tag simulator.

## Files and replay

The eight Lean modules `Rule30/ForwardLoomSwitch*.lean` end at
`ForwardLoomSwitchBlock`. In Python, `forward_loom_switch.encode`
constructs the full patch by default. A replay through tick D+120 uses
only the initial cells in that exact light cone, where D=5434l. The
test of eternal silence is in Lean. For a concrete run, try
`python -m research forward_loom_switch mc --suffix 001011`. States 1 and 2
merge and report at 10884, while state 0 stays silent.
