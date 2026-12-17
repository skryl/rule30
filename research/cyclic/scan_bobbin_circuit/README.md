# Generated Boolean inputs to Bobbin

The [Bobbin FIFO](../../forward_loom_bobbin/fifo/README.md) uses cyclic tag rules
`(10000,00100,01000,0,00110)`. One sweep reads exactly the queue present
at its start. A boundary records the ordered positions of all ones modulo
five and the next write position q modulo five. Empty queues stay empty.

For **any finite list of Boolean functions**, one fixed board takes an
assignment and generates the entire ordered FIFO for their output bits.
The board has five-bit slots. Each slot is all zeros except at one fixed
location containing a constant or a copy of a single input variable. No
gate results, branch dates or tape lengths are supplied with an assignment.
Variables can occur many times.

The resulting Bobbin computation continues on its own. At the next
sweep boundary, even the literal binary queue and command phase match
the target run after reading its initial word. They agree at every
subsequent command. Exhaustion is equivalent in the two executions.

This is a finite circuit compiler for the fixed source rules. Its board
can grow exponentially with circuit depth. It neither supplies an
unbounded program of fresh gates nor implements a Rule 30 interpreter.

## A signal and a regenerated gate

A false signal contributes no one positions. A true signal contributes
one position of residue 3. These are written `[]` and `[3]` below.
The two following rows are strings of **residues**, with A and B
standing for the signals to insert at each occurrence.

```
AND    3100AA000AAA13AB03AAB0AAABBB11AA11AA0033
NOR    3100AAA111AA13AAAABBBB13AAABBBB0333AABB0033AAA00AAA0033
```

For AND set x = a and y = b. For NOR use their complements. The first
sweep produces the following 15 residues with arithmetic modulo five.

```
3 1 1  (1+2x)^3  3  (2+x+y)  (3+3x+2y)  x x  3x 3x  3 3
```

Here the superscript means three copies. During the second sweep both
the length and the positions depend on data. The third sweep restores
the signal alphabet. The cursor is zero at each of these boundaries.

| x | y | After two sweeps | After three |
|---|---|---|---|
| 0 | 0 | 3333333333 | [] |
| 0 | 1 | 3333333333 | [] |
| 1 | 0 | 33333 | [] |
| 1 | 1 | 332333 | [3] |

The neutral cursor permits concatenating arbitrary circuits with the same
latency. To delay a constant residue string by one sweep, substitute
`0→0, 1→2, 2→1, 3→333033, 4→333303`. Iterate to obtain any latency.
A delayed variable uses the same substitution for a single 3 and marks
each resulting slot with that variable. A false variable leaves the
slots in place as five zeros each.

A parent template copies entire child boards into A and B. The other
positions are delayed to the common depth. After 3k sweeps the two
depth-at-most-k children have really written the inputs into the parent
template, which then executes in three more sweeps. For example

```
NOR(AND(a,b), NOR(a,b))
```

computes XOR with a generated outer gate. For a direct exhaustion
decision append one constant residue 0. False leaves a perpetual
`[0]` at q = 0. True gives `[3,0] → [1] → [3] → []`, after which
any remaining zeros drain. Shannon expansion into AND and NOR gives
this decision construction for any truth table.

## Generate a whole target word

For output position r modulo five, use two copies of its computed signal
as the inputs of AND. Delay two strings of 3s until the second sweep of
this AND has finished. Put j copies on the left and 5−j on the right,
where j = (r+2) mod 5. The next sweep consumes only 3s on false.
On true, the interior 2 in `332333` writes at exactly r. Either way
the cursor returns to zero. Place these circuits in target order, then
use an extra suffix of 3s to advance q to the target length modulo five.

For a list of m formulas and maximum depth D, the boundary after
3D+3 sweeps now has exactly the target FIFO and cursor. At 3D+4
sweeps its **entire binary queue** equals the target run at command m,
because the children of every queued one depend only on its residue.
The dates on the two runs agree modulo five. No intervention occurs
at either boundary. Actual command counts may depend on the assignment.

## Exact source width

Write S(n) = (5^(n+1)−1)/4, the slot count of a delayed 3. A leaf at
level k costs S(3k) slots. For a parent at level k+1 put n = 3k and
let L and R be the costs of its children padded to level k.

| Construction | Five-bit slots |
|---|---|
| AND | 15 + 5S(n) + 15L + 5R |
| NOR | 15 + 10S(n) + 20L + 10R |
| Direct exhaustion test | Formula cost + 1 |
| Route one output of cost L at n = 3D | 15 + 5S(n) + 20L + 5S(n+2) |
| Trailing adjustment | (m mod 5) S(3D+2) |

Multiply total slots by five for binary source cells. These identities
are proved in [Size](../../../Rule30/CyclicScanBobbinCircuitSize.lean).

## Connecting five-zero flags

The [adapter](../../../Rule30/CyclicScanBobbinCircuitAdapt.lean) also accepts a
signal yielding `[]` or **five residue zeros**. Four identical copies
suffice. Over three sweeps surround each copy by complementary runs of
3s, so it sees initial cursor sequences (4,1,0), (4,0,1), (4,0,3)
or (4,0,1). On true these make A = 3440011223, B = 23401,
C = 40123 and another B. On false all four are absent. Use these
generated strings in

```
3103310033A002B000033C3410000B0110004004110033
```

The last five sweeps produce exactly `[]` or `[3]`. All eight
intermediate boundaries remain neutral. This lets independently
computed order comparisons enter the same gate library.

## Replay and theorem index

Run `python3 -m research cyclic_scan_bobbin_circuit` for a six-bit target
`[a AND b, a NOR b, a, b, 1, 0]`. All assignments use 701,180
binary input cells. The replay updates a deque one literal command at
a time. It checks both boundaries and compares the next 100 commands.

| ab | Target | FIFO command | Full queue command | Full queue |
|---|---|---:|---:|---|
| 00 | 010010 | 998270 | 998361 | 0010000110 |
| 01 | 000110 | 1005370 | 1005461 | 000110 |
| 10 | 001010 | 1005770 | 1005861 | 0100000110 |
| 11 | 101110 | 1013070 | 1013161 | 1000001000000110 |

`python3 -B -m unittest discover -s tests -p test_cyclic_scan_bobbin_circuit.py`
checks the gate histories, generated XOR, all positional phases,
1,000 subsequent commands for each assignment and the comparator adapter.

Lean namespace `Rule30.ForwardLoom.Bobbin.Fifo.Circuit` includes

- [Run](../../../Rule30/CyclicScanBobbinCircuitRun.lean) and
  [Gate](../../../Rule30/CyclicScanBobbinCircuitGate.lean) for
  `Runs.append`, `delayed` and `Gate.fires`.
- [Board](../../../Rule30/CyclicScanBobbinCircuitBoard.lean) and
  [Compile](../../../Rule30/CyclicScanBobbinCircuitCompile.lean) for `scanned`,
  `Formula.correct`, `Formula.generated` and `Formula.computed`.
- [Wire](../../../Rule30/CyclicScanBobbinCircuitWire.lean),
  [Launch](../../../Rule30/CyclicScanBobbinCircuitLaunch.lean) and
  [Runout](../../../Rule30/CyclicScanBobbinCircuitRunout.lean) for `routed`,
  `launchAt`, `allGenerations`, `continued` and `equivalent`.
- [Verdict](../../../Rule30/CyclicScanBobbinCircuitVerdict.lean) and
  [Universal](../../../Rule30/CyclicScanBobbinCircuitUniversal.lean) for
  `Formula.decides`, `truthTable` and `execute`.
