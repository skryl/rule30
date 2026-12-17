# Which three-entry mark languages are regular?

Fix any three binary appendants and a designated instruction. The language consists of the initial tapes on which the program eventually reads a one at that instruction. The empty tape is silent.

The following is a complete test using **only the two unmarked appendants**. Either ordering of them may be used as A and B.

The language is **nonregular** exactly when all four conditions hold for one of the orderings.

1. A has no ones and its length is not divisible by three.
2. The positions of all ones in B agree modulo three.
3. The number k of ones in B is not divisible by three.
4. Either k is one or the length of B is divisible by three.

In every other case the language is regular. Moreover, the **regular cases are exactly those admitting a constant bound on the first marked pass**, independent of the input. The same bound of 13 passes works in all of them. In the nonregular cases there are first marks at every positive pass index, counting the initial pass as zero. The [logarithmic upper bound](../trim/README.md) and [decidability theorem](../triad/README.md) hold in both classes.

| Unmarked entries | Result | Reason |
| --- | --- | --- |
| `10`, `01` | Regular | Both produce a one |
| `0`, `100` | Nonregular | One productive position |
| `0`, `100100` | Nonregular | Two equal residues and length six |
| `0`, `1001000` | Regular | Two equal residues and length seven |
| `0`, `110` | Regular | Two distinct residues |
| `0`, `100100100` | Regular | The three copies reset the deleting phase shift |

These statements concern finite-state reading of the original binary tape in its given order. They do not settle which finite devices can recognize a hit by measuring a subsequent Rule 30 spacetime history.

## The finite-state construction

Use the [three-color representation](../triad/README.md). For every fixed pass count, an automaton can stream the input exactly once without storing a growing queue. Its state for zero passes has one value. Its state at depth j+1 consists of the current phase, a Boolean recording whether a mark has appeared, and three depth-j states.

On each color, emit its children into all three lower states. These states started at the three possible incoming phases for the next generation. Update the current phase by the length of the corresponding appendant. At the end, the final phase chooses the correct lower state. Accept if the current mark flag or that lower state accepts. An extra layer on the binary input advances the color on every bit and sends the color downstream only on a one. Again three initial hypotheses handle the unknown ending phase. [Store](../../../Rule30/CompassClassStore.lean) proves the update and its exact answer. [Finite](../../../Rule30/CompassClassFinite.lean) gives bounded injective integer encodings of all these states.

The productive cases have bound 12 on the first marked index by [Trim](../../../Rule30/CompassTrimBound.lean). For the deleting cases, [Easy](../../../Rule30/CompassClassEasy.lean) applies the smaller bounds in the preceding proofs and one additional reduction. If B has length divisible by three and produces a monochrome block of k colors with k divisible by three, the next generation consists of groups of k identical symbols. The net phase increment of every complete group vanishes. After collapsing the groups the phase is fixed, so at most two additional passes suffice. These arguments give the 13-pass automaton in all regular cases.

## Why every exception needs unbounded memory

Write a and b for the two unmarked colors corresponding to A and B, and r for the common residue of B's ones. As before, color two is the mark. At pass j, work with groups of M identical symbols where M is k to the power j.

* An a-group produces nothing and shifts the phase by M times the length of A. This is nonzero modulo three.
* A b-group emits a group of Mk copies of a single color. All members agree because either M is always one or B has zero increment.

The group representation is exact at every level by [Scale](../../../Rule30/CompassClassScale.lean). Let δ be `2−b` modulo three, and choose a base phase p with `p+δ+r=a`.

For a desired child c, insert at most two a-groups to set the current phase to `c−r`, then one b-group, then at most two a-groups to restore p. Call this a lift of c. Concatenating the lifted blocks emits the entire desired word in the next generation. If a lift starts at phase `p+s`, every emitted color is shifted by s and the ending phase is again `p+s`. [Exception](../../../Rule30/CompassClassException.lean) proves these identities.

Construct a left word at level n by lifting a short string of a's that shifts the phase by δ. Construct a right word at level m by lifting one b. At each earlier level use the lift for that generation's group size. For a fixed program, the left word depends only on n and the right word only on m.

* At equal levels, both sides unwind together. The left side then shifts the phase by δ. The b on the right produces a, and the next generation deletes everything. No mark occurs.
* For n smaller than m, the left side shifts the phase while the right side still has a lift. The underlying right word contains b. Its shifted child is `b+δ=2`. This is the first mark, in generation n+1.

[Tower](../../../Rule30/CompassClassTower.lean) proves both cases. [Language](../../../Rule30/CompassClassLanguage.lean) converts them into binary inputs. A fixed initial zero pad aligns the first color. Each color i is encoded by a three-bit block whose only one is at position i. A fixed final zero pad selects p. The pads preserve the split into independent prefixes and suffixes.

For any n smaller than m the same right suffix at level m distinguishes the left prefixes at levels n and m. Consequently no deterministic finite automaton with an end-of-input decision can recognize the language. The same construction precludes a constant bound on first hits.

## Lean and checks

In `Rule30.Rotor.Front.Pair.Compass.Class`, the final [test](../../../Rule30/CompassClassTest.lean) proves the following for every target t with three entries.

* `classification` proves the Boolean inspection of appendants equivalent to the existence of a bounded deterministic state encoding.
* `short` proves that regularity implies a first-hit bound of 12, counting from zero.
* `boundedIff` proves that regularity is equivalent to existence of any constant pass bound.

```sh
lake build Rule30.CompassClassTest
python3 -m unittest discover -s tests -p test_compass_class.py
python3 -m research compass_class --rules '10,01,'
python3 -m research compass_class --rules '0,100100,' --levels 3 4
```

The [replay](compass_class.py) builds distinguishing binary inputs. For `0,100100,` and levels 3 and 4 the 1,154-bit input first marks in generation 4. The 1,538-bit input with the same suffix and equal levels stays silent. The [tests](../../../tests/python/compass/test_compass_class.py) vary the designated phase, both orderings, both phase increments, the productive residue and counts from zero through five. The general claims rest on the Lean proofs.
