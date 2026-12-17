# A separate initial mask for every logical instruction

[Weft](../../../Rule30/CopperWeftResult.lean) compares two arbitrary finite strings
of equal length on one autonomous Rule 30 orbit. A single moving register
stores a bit, checks it on the next instruction, and remembers every
earlier rejection. **Every cell of the entire initial row depends on at
most one literal input bit.** The same separation works for arbitrary
programs of three-state transformations.

One consequence is a fixed detector for the five-rule
[Bobbin Lace family](../../bobbin/lace/README.md). On a list of pairs `(a,b)`, supply
the bits in alternating order. From tick zero watch for **0011 across
sites −2 through 1**. This word appears exactly when the corresponding
Lace source eventually exhausts. Nothing in the installer compares bits
or chooses an alarm date according to the answer.

## Why the initial masks separate

The [Switch register](../../forward_loom/switch/README.md) implements all 27
transformations in fixed four-letter blocks. Normally the inverse
preparation of an entire tape can mix inputs. Insert a run of swaps
before each block. After p raw letters, the next run uses 22p swaps.
Their net action is the identity. The new total is 23p+4.

The following geometry gives an exact split.

1. Let B be the register site at tick T = 78p. Replace everything after
   the first p letters by swaps. At T the lower plate is bare up to B.
   The [backward bound](../../../Rule30/CopperWeftWest.lean) makes its initial
   row bare below B−32T.
2. Replace the first p letters by swaps and keep the later commands.
   The initial controller is bare at and above C = B−T−117·22p. The
   actual controller agrees with the first reference above that cut.
   This [upper bound](../../../Rule30/CopperWeftEast.lean) uses the fact that a
   rightmost difference moves one cell east every tick.
3. Since C+2T = B−32T, the two forward light cones cover the whole
   row at T. Splicing the second reference below C and the first
   above it gives exactly the intended row at T. Their identical
   high tails let [left permutivity](../../../Rule30/CopperWeftCone.lean)
   recover equality all the way back to initialization.

[Split](../../../Rule30/CopperWeftSplit.lean) proves this for arbitrary earlier
and later letters. [Slice](../../../Rule30/CopperWeftSlice.lean) iterates it.
At a given input length the two complete constant rows for all zeros and
all ones suffice. The theorem `masks` gives the initial value at each
site by picking from those rows using just one assigned input bit.
The initial state and both exteriors are fixed for the comparison.

## What the orbit computes

The shared three-state register starts in A. A or C after loading a
bit represents 0 or 1, respectively. B records failure permanently.

| Instruction | A | B | C |
| --- | --- | --- | --- |
| Store 0 | A | B | B |
| Store 1 | C | B | B |
| Check 0 | A | B | B |
| Check 1 | B | B | A |

Thus both 00 and 11 let the same register check a later pair. A mismatch
survives all later instructions. The `progress` theorem exposes this
conjunction in **one raw cell after every complete prefix**. For m total
bits and j completed bits put N(0)=0 and N(j+1)=23N(j)+4. At tick
78N(j), read site 12 + 2717N(m) − 39N(j) for A. Two sites west indicates
C. These moving sites are explanatory. Only the stationary detector
decides the alarm. The first alarm on equality is at tick 5434N(m)+16.
On disagreement no tick ever gives the word.

The time and space costs grow exponentially. For one pair N(2)=96
and the first report is at tick 521,680. Two pairs already need 50,880
raw letters. The program checks arbitrarily many pairs, but its register
has only three states. This directly recognizes the exhaustion predicate
of the restricted source family. It does not replay Bobbin commands or
generate further control from an unbounded queue.

## Verification

```sh
lake build Rule30.CopperWeftResult
python3 -m unittest discover -s tests -p 'test_copper_weft.py'
python3 -m research copper_weft 1 0
python3 -m research copper_weft 1 1 --stationary
```

The replay constructs each mask independently and clips unused sites
outside the exact sample cones. The default checks the moving register.
The optional stationary scan covers every tick through four after the
possible report. All four one-pair inputs were replayed with AVX-512.
The unit tests also compare a jointly prepared controller against the
disjoint assembly. The general separation proof and the infinite silence
on mismatch come from Lean.
