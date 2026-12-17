# Moving registers in Rule 30

Start with an infinite line of bits. Every tick, each site becomes
`left XOR (center OR right)`. Each experiment below uses this same update
everywhere. Once the initial row is set, the computer runs without intervention.

The registers travel **two sites left in four ticks**. At each checkpoint,
read a short word starting two sites farther left than last time. The word
contains the next state and the separators needed to repeat the operation.
Every construction allows an arbitrary continuation to the right of the
specified startup word. All strings here run left to right in order of
increasing site number.

## Two bits and a command

Place `X110Y` at sites 0 through 4. Lean calls these bits `a` and `b`.
The six sites immediately to its left contain `C01110`. After four ticks
the five-site register has moved to sites −2 through 2, with values

```text
X' = X XOR (NOT C)
Y' = Y XOR (NOT X)
```

Both expressions use the old state. Halfway through the operation, at
tick 2, site 2 holds `X XOR Y`. At tick 4 that very site holds its
complement, the new Y. As a check on causality, a separate experiment
that overwrites just the scratch site with a bit v at tick 2 yields
`Y' = NOT v` and leaves the new X, separators and periodic prefix intact.

| Operation | Initial row, with the vertical bar just before site 0 | Effect |
| --- | --- | --- |
| 0 | `…0100 0100 1110 │ X110Y` | Decrement X + 2Y modulo four |
| 1 | `…1110 1110 1110 │ X110Y` | Flip Y if X is zero, keep X |

The leftmost four-site block repeats indefinitely. Each row regenerates
its own command. For example, with operation 0 and starting bits `00`,
the successive pairs are `00 → 11 → 01 → 10 → 00`, representing
`0 → 3 → 2 → 1 → 0`. X is the least significant bit.

The [Lean proof](../../../Rule30/MovingCounter.lean) checks the local effect in
`Register.act`, the repeating background in `Prefix.next`, and the
induction in `orbit`. See `counter`, `controlled`, `response`,
`scratch_orbit` and `change_register` for the readouts and interventions.

## Mixing the two instructions

A list of n commands needs a patch of 6n + 5 sites, with zeros sufficient
on both sides. The compiler starts at the end of the desired list.
For each command it writes `C01110` next to the register and reconstructs
the cells farther left so four ticks reveal the remaining commands.
The leftmost input to a four-tick cone enters by XOR. Once its other
eight inputs are fixed, there is exactly one choice that gives the
desired output. The same compiled prefix works for all four initial pairs.

For example, run `01010` on `XY = 10`. Put these 35 sites at −30 through 4,
ignoring spaces and the separator.

```text
110111 110101 111111 110001 001110 │ 11100
```

| Tick | Register start | Six sites to its left | Register | X + 2Y | Scratch two ticks later |
| ---: | ---: | --- | --- | ---: | ---: |
| 0 | 0 | 001110 | 11100 | 1 | 1 |
| 4 | −2 | 101110 | 01100 | 0 | 0 |
| 8 | −4 | 001110 | 01101 | 2 | 1 |
| 12 | −6 | 101110 | 11100 | 1 | 1 |
| 16 | −8 | 001110 | 11100 | 1 | 1 |
| 20 | −10 | — | 01100 | 0 | — |

The conclusion is about the scheduled checkpoints. Rule 30 keeps evolving
after the program ends. See `Compiled.next`, `split`, `finite` and
`program_result`.

### Exactly eight final transformations

X can be preserved or flipped. For each possible **initial** X, the
program can independently preserve or flip Y. This gives eight distinct
permutations. Each row lists one program in execution order and the
resulting pairs for all four inputs.

| Program | Effect on X | Flip Y when | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- | --- | --- |
| empty | keep | never | 00 | 01 | 10 | 11 |
| `1` | keep | X = 0 | 01 | 00 | 10 | 11 |
| `001` | keep | X = 1 | 00 | 01 | 11 | 10 |
| `00` | keep | always | 01 | 00 | 11 | 10 |
| `10` | flip | never | 10 | 11 | 00 | 01 |
| `0` | flip | X = 0 | 11 | 10 | 00 | 01 |
| `000` | flip | X = 1 | 10 | 11 | 01 | 00 |
| `01` | flip | always | 11 | 10 | 01 | 00 |

Lean proves this classification in `normal`, `realize`, `distinct` and
`injective`. The bound concerns the final two bits. Longer programs
can have different intermediate traces.

## Two three-bit experiments

These are separate startup patterns. In both, set three individual
input cells independently. After eight ticks read the first packet at
site −4. Checkpoint k occurs at tick `8 + 4k` and starts at site
`−4 − 2k`. The guard cells inside each packet can depend on the state,
so arbitrary edits to a running packet need not preserve its encoding.

### Counter with a mode bit

Start with `…1110 1110 │ A1B100(!D)100000`. Here `(!D)` is a single
cell holding the complement of D. The three data sites are 0, 2 and 6.
At each checkpoint read A, B and D directly from offsets 0, 4 and 8
of the nine-site packet. The first checkpoint recovers the inputs.
Every following one applies

```text
A' = A
B' = B XOR (NOT A)
D' = D XOR A XOR B
```

With A = 0, the pair B + 2D increments modulo four. With A = 1,
B stays fixed and D flips if B = 0. See `Three.Starts.adjust`,
`Three.readout`, `Three.count`, `Three.modes` and `Three.persistent`.

Two ticks after each checkpoint the same row also gives a half-adder.
At offsets 2 and 5 from the old packet start, read A XOR B and A AND B,
respectively. Lean checks both sites in `Three.Ready.halfAdder`.

### Repeated encoded Toffoli

Start with `…0100 0100 │ A1B0D010000`. This time the input sites are
0, 2 and 4, with no inversion. Read a seven-site packet w starting
at the checkpoint position. The same decoding rule applies every time.

```text
A = w[0]
B = NOT (w[5] XOR w[6])
D = w[4] OR (w[0] AND NOT w[5])
```

The packet initially represents the three inputs. Each subsequent
checkpoint keeps A and B and sets `D' = D XOR (A AND B)`.
This is a Toffoli gate, also called controlled-controlled-NOT.

| ABD | Seven physical cells | Next ABD |
| --- | --- | --- |
| 000 | 0100001 | 000 |
| 001 | 0100101 | 001 |
| 010 | 0100000 | 010 |
| 011 | 0100111 | 011 |
| 100 | 1011010 | 100 |
| 101 | 1011001 | 101 |
| 110 | 1110011 | 111 |
| 111 | 1110111 | 110 |

For a direct test of the AND, initialize D = 0. Site 0 at tick 8 is zero.
Site −2 at tick 12 is A AND B. This pair of readings repeats eight ticks
later, four sites farther left. No decoder is needed for that output.
For either initial D, two ticks after any checkpoint the site at offset
1 from the old packet start also holds A AND B, by `Toffoli.Ready.scratch`.

Lean verifies one-cell input changes in `Toffoli.Starts.adjust`, loading
in `Toffoli.Starts.load`, the local transition in `Toffoli.Ready.close`,
all checkpoints in `Toffoli.readout` and the physical AND in
`Toffoli.conjunction`.

## What is still missing

Each three-bit experiment repeats the same operation. The encoded Toffoli
has six fixed states and one two-cycle. A general reversible circuit would
need a way to feed outputs to other gates with different controls and
targets. Turing universality would also require access to unbounded
storage and a simulation proof for arbitrarily long computations.

To check all register results from the repository root, run
`lake build Rule30.MovingCounter`.

## Reproduce the experiments

```sh
make moving_fast
python3 -m research moving --discover
python3 -m research moving 10 --mode program --code 01010
python3 -m research moving 000 --mode three --rounds 4
python3 -m research moving 110 --mode toffoli --rounds 3
```

The native search enumerates the two-bit layouts and checks them against
all four possible right contexts. The last two commands replay the separate
three-bit examples in exact physical light cones.
