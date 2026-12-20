# One computed bit can drive the next instruction

The [signed unit register](TWENTY_THREE_TALLY.md) has a nonnegative
mode that supports destructive tests. A test writes its answer to one
Rule 30 cell. A receiver consumes that bit and produces the next register
value. The next instruction can be another test, an arithmetic operation
or a three-input gate. The instruction order is fixed at initialization.

## Run it

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_decision --trial 3
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_decision.py'
```

The first command runs this program twice from the same initial row.

```
+1 +1 001 F11 +1 010 F10 +1 -1 P F11 Z
```

The ordinary run never edits a cell. The separate diagnostic changes
one site immediately after reading the fourth instruction's output
at tick 624. Instruction numbers start at zero.

| Operation | What it computes | Ordinary output | Diagnostic output |
|---|---|---:|---:|
| `+1 +1` | Count up twice from zero | 2 | 2 |
| `001` | Is the count at least two? | 1 | 1 |
| `F11` | Negate the bit | 0 | 1 after the edit |
| `+1` | Add one | 1 | 2 |
| `010` | Is the count exactly one? | 1 | 0 |
| `F10` | Copy the bit | 1 | 0 |
| `+1 -1` | Increment and decrement | 1 | 0 |
| `P` | Is the count positive? | 1 | 0 |
| `F11` | Negate the bit | 0 | 1 |
| `Z` | Is the count zero? | 1 | 0 |

Both runs return to the same register format at tick 2020 and ray 3012.
The replay locates the marker by sampling the actual forward orbit. It
uses the bit-parallel runner when available. Reading an intermediate
register is optional. No sampled value goes back into an ordinary run.

## Instruction set

Ray `n` means site `t−n` at tick `t`. On a boundary the register
`q = 2i+c` consists of `i` complete twelve-tick pulses followed by the
marker for bit `c`. Each instruction receives an arbitrary unread
continuation and leaves that continuation exactly at its exit port.
The contact offsets below are measured from the incoming tick and ray.

| Instruction | Input condition | New value | Ticks | Rays | Contact (ticks, rays) |
|---|---|---|---:|---:|---|
| `+d`, `-d` | `d` a bit, result nonnegative | `q ± d` | 228 | 336 | — |
| `Z`, `P` | Any natural | Zero or positive predicate | 92 | 137 | (6, 2) |
| `abc` | Any natural | Choose `a` at 0, `b` at 1, `c` at ≥2 | 102 | 149 | (16, 14) |
| `Fbc` | `q` is one bit | `c XOR (q AND b)` | 164 | 248 | (66, 95) |

The short tests and all eight three-entry tables return a single bit.
They discard the old count. Their contact is the low bit of the
17-ray word `0xd29a` or `0xd29b`, written low bit first. The remaining
16 rays and all material west of them agree in both cases. Changing
a table to its complement in the ordinary initializer makes the two
runs differ at **only this contact** on the contact row. The proof
applies to every incoming count and arbitrary continuation. The
receiver has 86 ticks left to turn that cell into the next marker.

## A Toffoli result that is consumed

The `Fbc` instruction uses the [four-bit register's gate](../../general/grid_revisit/VISIT_QUAD_PULSE.md).
Four 14-ray records produce three pulses. After 20 ticks, one full
pulse and the first eight trits of the next have passed. At this time
the gate receives the remaining trace

```
Q[8:]  Q  M_h           Q = 200212201220
                          M_0 = 20020201222
                          M_1 = 200212200020
```

At the gate port the independent cells B and C are at offsets 38 and
39. In this short instruction the program supplies them. The longer
Quad construction can evolve the register before the gate. Across all
eight inputs the same 74-ray extension `0x200acb373d98c2f1555` works.
A further 76 rays receive the result. The gate's schedule relative to
its own port is

```
tick   0    ray   0     incoming H marker trace, B and C present
tick  46    ray  39     generated C' = C XOR (H AND B)
tick  96    ray 116     22202 if C'=0, 22201220 if C'=1
tick 144    ray 192     M_(C') and the entire prescribed suffix
```

The `Switch` proof also considers both assignments to the single C′ site
for all eight incoming triples. Either assignment selects the new
marker, with the same unread continuation. That gives a causal test of
this wire. The earlier `Full` plate established the correct truth table
with a different 82-ray extension and a 110-ray receiver.

## How far this goes

Every finite legal list works on one unmodified orbit. The same program
accepts either initial bit by changing only site −9. All scripts have
blank east and the same twenty-site western period in the same phase.
The encoder prepares each piece for its scheduled entry time by
inverting the known boundary histories. Its inputs are the instructions
and the initial bit. They contain no list of expected answers.

The register has no fixed size limit. A test turns it into one bit.
The three-input operation exports one bit, so its two program operands
do not become independently rewritable registers. These results give
physical data flow through a finite list. They do not give a reusable
second unbounded register, unrestricted program control, or a stationary
halt alarm. The replay's moving contacts are scheduled observations.

## Lean map

The module prefix is
`Rule30.BobbinRelayRailTwentyThreeParallelFieldWrite`.

| Modules | Result |
|---|---|
| `Resolve` through `ResolveTrial` | Short tests, single-site contact, complement and diagnostic theorems |
| `Decision` through `DecisionPair` | Eight tables, exact continuation, complement changes one site |
| `QuadTrace`, `QuadFuture`, `QuadRelease` | Earlier eight-case transfer |
| `QuadSwitchHead`, `Pin`, `Trace`, `Release`, `Op` with the `QuadSwitch` prefix | Generated Toffoli site, arbitrary diagnostic assignment, short instruction |
| `Mixed`, `MixedRun` | Legal operations and finite programs with arbitrary continuations |
| `MixedContact` | A diagnostic contact after any legal prefix feeds a legal continuation |
| `MixedClean`, `MixedStock` | Finite initialization, common exteriors and entry bit |
