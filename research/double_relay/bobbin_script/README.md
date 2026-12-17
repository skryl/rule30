# One eight-phase table with a rewindable program

[`Script.fixed`](../../../Rule30/DoubleRelayBobbinScriptSource.lean) constructs a
single cyclic tag program with eight appendants. It reads an arbitrary
finite two-counter program and its configuration from the initial word.
Its tape empties exactly when that machine halts. No source execution
bound or future branch choices are needed to prepare the input.

The interpreter has 18 states. Each program row is stored just once in
each of two [banks](../bobbin_script_deck/README.md). The compiled
table is fixed even when the number of source labels changes.
[`Script.totalExact`](../../../Rule30/DoubleRelayBobbinScriptCost.lean) gives
**103,080,788,024 bits** across the eight appendants. The construction
uses a symbolic representation for practical replay.

## How the interpreter runs

The [source instructions](../../../Rule30/TwoMachine.lean) are increment X,
increment Y, conditional decrement X, conditional decrement Y and halt.
Encode the entire table once in increasing label order. A field n
contains n zeros and a final one. A row contains three fields.

| Instruction | Opcode | First destination | Second destination |
| --- | ---: | --- | --- |
| halt | 0 | 0 | 0 |
| increment X | 1 | next | 0 |
| increment Y | 2 | next | 0 |
| decrement X | 3 | nonzero exit | zero exit |
| decrement Y | 4 | nonzero exit | zero exit |

The [fixed control](../../../Rule30/DoubleRelayBobbinScriptProgram.lean)
runs on X, Y and a third counter Z initialized to the source label.
Each of its [commands](../../../Rule30/DoubleRelayBobbinScriptTypes.lean)
reads one bit, rewinds, increments, tests and conditionally decrements,
or halts.

1. At the start of a cycle, test Z. Each positive decrement skips three
   complete fields. The zero exit selects the opcode at the current row.
2. Read the unary opcode and perform its operation on X or Y. A positive
   decrement or increment selects the first destination. A zero test
   leaves the counter unchanged and skips the first destination.
3. Every zero in the selected destination increments Z. Its terminating
   one triggers a rewind, restoring the whole program. The next cycle
   starts with Z equal to the chosen branch label.

The [search proof](../../../Rule30/DoubleRelayBobbinScriptRun.lean) covers every
row and both destinations, including zero. [`Script.instruction`](../../../Rule30/DoubleRelayBobbinScript.lean)
returns the updated configuration and rewound script after a positive
number of commands. A halt enters a fixed stopped state. The converse
follows by induction on an actual interpreter halting time.

## Size and scope

Each bank holds 2^X, 2^Y and 2^Z active register cells and L script slots.
A script slot stores both the original bit and the changing bit of a
finite-difference code. Reading uses prefix parity followed by a broadcast.
A rewind restores the changing bits from the originals. The same prefix
and broadcast pair can conditionally halve a selected active population.
The [bank proof](../../../Rule30/DoubleRelayBobbinScriptDeck.lean) preserves these
meanings after every command, including an arbitrary number of rewinds.

The deck has 27 cell types per label and 486 in all. The [Track
compiler](../../double_relay_bobbin_track/overview/README.md) therefore uses B = 4096.
Every two-letter output consists of two unflagged live letters. Each
contributes a short frame of 16B+1 bits, with another such frame for
the shadow. The maximum request is exactly 48B+3. Hence the common
substitution word has length 16B(48B+3) = 12,885,098,496 bits.

With m source labels, L ≤ m(2m+5). Set V = 2^X + 2^Y + 2^Z + L.
The deck starts with 2V+1 cells including the separator. The
[exact initial tape length](../../../Rule30/DoubleRelayBobbinScriptInput.lean)
in ordinary tag bits is

    8 · ((2V+2) · 12,885,164,032 + 8,192 + 2^Z · 32,768).

The overhead for the register populations can be exponential in the
initial values. For the example below L = 30 and the tape already has
7,215,692,185,600 bits.

[`Script.moving`](../../../Rule30/DoubleRelayBobbinScriptSource.lean) transfers
the equivalence to the moving Queue observer on a finite patch between
blank Rule 30 exteriors. Its external observation parameters are fixed
by this one table. Autonomous detection at a fixed site remains open.
The [diagonal result](../bobbin_diagonal/README.md) rules out a
complement recognizer or total decider in the stated two-counter
interfaces on the family of encoded inputs.

## Replay

```
lake build Rule30.DoubleRelayBobbinScriptInput Rule30.DoubleRelayBobbinDiagonalSource
python3 -B -m research double_relay_bobbin_script_deck --x 1 --passes 64
```

The [binary replay](../bobbin_script_deck/double_relay_bobbin_script_deck.py) starts with label
zero and (X,Y) = (1,0). It recovers label 1 and (0,0) after 18 controller
passes, then label 0 and (0,1) after 50. These boundaries are at 273 and
759 binary sweeps respectively. The packed execution also counts the
underlying individual cyclic tag pops.
