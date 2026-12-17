# Two counters on a one-bit scan controller

The [counter compiler](../../../Rule30/PentaCounter.lean) implements every
finite two-counter program on a single legal [Penta
controller](../../../Rule30/PentaModel.lean). The controller and its alphabet depend
only on the program and its label set. The initial word contains the
starting label and both counter values. Every instruction, including both
exits of a conditional decrement, regenerates its own successor word until
a halt erases the word. There is no bound on revisiting a label.

The main theorem `Rule30.Penta.Counter.correct` is

```lean
Reaches (controller p) (input s) [] ↔ Halts (Two.step p) (Two.stopped p) s
```

`progress` supplies a cycle on every reachable nonempty word. For a
legal controller [cycle determinism](../../../Rule30/PentaDeterminism.lean) forces
the next word, including on the second half of a test. These facts concern
the scan controller. The translation to a five-appendant binary tag system
uses a separate [compiler](../../../Rule30/PentaFive.lean). A Rule 30 implementation
and a local halt detector require additional results.

## Why decrement works

Each register starts with one letter L for zero. An increment uses the
substitution σ. A forward wing at value n is σ applied n times to L. A
second wing stores the reverse of the first. The substitution on this wing
reverses the *image* of every letter.

| Letter | Image | Weight |
| --- | --- | --- |
| L | U | 1 |
| R | LUR | 3 |
| U | V | 2 |
| V | LVR | 4 |

The [inverse](../../../Rule30/PentaCounterInverse.lean) uses just one bit. On the
forward wing L checks 0 and sets 1, R checks 1 and sets 0. Both disappear.
U emits L or R according to the bit. V emits U or V. Every full image
decodes to its old letter and returns 0 to the next image. A positive
counter is a concatenation of such images, so the scan ends at 0.
Zero is a lone L and ends at 1. The mirror swaps the two checks and their
updates, restoring the incoming 0 at the end of the register.

Three cells separate the wings. If the bit is 1, the two outer cells
restore an L on each side, preserving zero. The central cell emits a
single answer carrying the bit. [The first
scan](../../../Rule30/PentaCounterBroadcast.lean) rotates the original prefix
through this central cell to the end. The new word is

```
selected back | other register | selected front | answer
```

On the next scan the unique final answer sets the bit for the entire
word. Every cell changes its label to the same selected successor.
Rotating the selected back and, for a test of X, the untouched Y register
restores the original order X then Y. The answer expands into the three
middle cells. Increment takes one cycle, either decrement exit takes two,
and halt takes one cycle to erase everything.

## Size and replay

Each program label has two registers in two stages with eleven cells each,
plus two answers. The alphabet therefore has 46 letters per label. Each
letter emits at most three letters. The weights above double under σ,
so each wing of value n has total weight 2ⁿ and length between 2ⁿ/4 and
2ⁿ. The whole input length is at most 2(2ˣ + 2ʸ) + 6.
[Cost](../../../Rule30/PentaCounterCost.lean) proves these bounds.

```sh
python -m research penta_counter 4 1
python -m unittest discover -s tests -p 'test_penta_counter.py'
```

The sample repeatedly transfers one unit from X to Y, then takes the
zero exit. From X = 4, Y = 1 the last live configuration has X = 0,
Y = 5 after 14 controller cycles. Cycle 15 erases it.
`penta_counter.cycle` uses only the symbol table and scan rules.
`replay` checks each resulting word against an independent two-counter
interpreter. These cycle counts are at the symbolic level.
