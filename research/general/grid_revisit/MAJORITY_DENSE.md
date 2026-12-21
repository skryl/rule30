# Nine adjacent bits, a repeated update and a physical NOR output

Load any of the 512 possible words on nine adjacent cells. A common
21-cell clock makes the word change every 128 ticks and restores all
nine bits after 4096 ticks. The same dynamics give two kinds of output.

* A scheduled observation of five cells on one moving ray can recognize
  **any one of the 512 starting words**, with a different date for each.
* A longer board sends **the NOR of two independent inputs** to a fresh
  physical register. Each input changes exactly one site on the initial
  row. The output can start a sequence of NAND instructions while the
  original register keeps running.

The first result uses an external reader. The second performs an actual
handoff inside Rule 30. Both constructions have fixed register width.
Neither gives a stationary all-time halt detector or unbounded memory.

## The register

At tick t, write Xᵢ for the cell at ordinary site t+i. Site zero holds
the low bit of the initial integer. Fill sites 0 through 29 from the low
bits of `0x2f12d400 | word`. Use zeroes farther east. Any western
continuation works. The coordinate change gives

```
Xᵢ(t+1) = Xᵢ(t) XOR (Xᵢ₊₁(t) OR Xᵢ₊₂(t)).
```

The 21 clock sites return after 128 ticks. At each such turn the top
four register bits follow these simultaneous updates.

```
X₈′ = NOT X₈
X₇′ = NOT X₇
X₆′ = NOT (X₆ XOR X₇)
X₅′ = NOT (X₅ XOR (X₈ AND NOT X₆))
```

The same turn updates the five lower bits too. The complete map is
a permutation. Its 32nd power is the identity and word 16 first
returns on turn 32. Every bit remains physically present. At the
first turn replacing only X₆′ changes X₅ on the following turn
whenever the initial X₈ was low.

## Recognizing one of 512 words

A run of n+1 zeros on ray zero starting at tick t is equivalent to
**all 2n+1 sites from t to t+2n being zero at tick t**. To see the
reverse implication, a zero stays low for one tick only if both its
eastern neighbors are low. Repeating the argument recovers the entire
triangle base. Forward evolution of that blank base gives the other
implication.

Two different initial words on the same eastern clock can never both
clear at the same tick. Their rightmost disagreement stays on its ray
forever. Lean separately checks that all 512 words *do* clear by tick
1924. It advances all rows packed in one integer, keeping two zero
guard cells between adjacent lanes. This is a finite result for nine
bits. The triangle argument works at arbitrary width.

For example word 42 clears at tick 87. At ticks 87 through 91, look
at sites 87 through 91 respectively. All five readings are zero
exactly for word 42. The same test works 4096 ticks later and at
every subsequent period. No assertion is made about low runs at
unselected dates.

## Sending the result to another program

Translate the register 29 sites west, so Xᵢ at time t now means the
cell at site t+i−29. Start it at word `85 + 128*A + 256*B`.
The first nine sites now hold X₇ = A, X₈ = B, X₆ = 1 and X₅ = 0.
The first turn writes X₆′ = A, X₅′ = 1 and X₈′ = NOT B. The next
turn uses X₆′ and X₈′ to write X₅″ = NOR(A,B).

| Tick | Ordinary site or cut | Value |
| ---: | --- | --- |
| 0 | −22 and −21 | A and B |
| 128 | 105 | X₆′ = A |
| 256 | 232 | X₅″ = NOR(A,B) |
| 528 | 143 and 144 | first distinguishing trit, 1−X₅″ |
| 613 | cut 523 | M register carrying X₅″ and exact continuation |
| 655 + 1063k | 72 − 536k | raw accumulator after k NAND operations |

Here cut n reads the pair at sites t−n+1 and t−n+2. Encode pairs
00, 01 and 1* as trits 0, 1 and 2. The 361-ray routing header begins
immediately west of X₅ and includes the five lower bits. It produces
one common trit history through tick 527. This lets a common western
receiver start in the correct state at the first difference. The
marker it releases is the input to the existing
[NAND accumulator](../../../Rule30/BobbinLogicTailBoundaryPulseNand.lean).
No header or receiver value depends on A or B.

The proof includes all 16 cases obtained by assigning X₆′ = V and
X₅″ = Z in separate intervention experiments. The second generated
bit before its replacement is NOR(V,B). The physical marker and
subsequent NAND stream use Z. The ordinary orbit is the case that
leaves both generated values unchanged. Eventually repeating NAND
operands admit common ultimately periodic exteriors. An arbitrary
finite operand prefix also works with zero exteriors.

## Replaying the results

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_dense 16
python -m research.general.grid_revisit.grid_revisit_majority_dense 42 --query 42
python -m research.general.grid_revisit.grid_revisit_majority_dense 43 --query 42 --cycle 1
python -m research.general.grid_revisit.grid_revisit_majority_dense --nor 0 0
python -m research.general.grid_revisit.grid_revisit_majority_dense --nor 0 0 --first
python -m research.general.grid_revisit.grid_revisit_majority_dense --nor 0 0 --nand 1101101
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_majority_dense.py'
```

The last simulation gives `10110110`, starting with the generated
NOR value. The tests sample actual rows and compare all 528 common
trits on every unedited input.

## Lean entry points

The namespace is `Rule30.Grid.Revisit.Majority.Trail`.

* [Dense.window](../../../Rule30/GridRevisitMajorityTrailDense.lean)
  and [Dense.detected](../../../Rule30/GridRevisitMajorityTrailDenseWord.lean)
  give the arbitrary-width criterion.
* [Packed check](../../../Rule30/GridRevisitMajorityTrailDenseNineCheck.lean),
  [lane proof](../../../Rule30/GridRevisitMajorityTrailDenseNineLane.lean),
  [readout](../../../Rule30/GridRevisitMajorityTrailDenseNineRead.lean),
  [permutation](../../../Rule30/GridRevisitMajorityTrailDenseNinePlan.lean),
  [Dense.Nine.query](../../../Rule30/GridRevisitMajorityTrailDenseNineOrbit.lean)
  and [live gates](../../../Rule30/GridRevisitMajorityTrailDenseNineGate.lean)
  verify the nine-bit construction.
* [Common histories](../../../Rule30/GridRevisitMajorityTrailDenseReleaseCheck.lean),
  [Release.drive](../../../Rule30/GridRevisitMajorityTrailDenseRelease.lean),
  [Release.combined](../../../Rule30/GridRevisitMajorityTrailDenseReleaseOrbit.lean)
  and [Release.read](../../../Rule30/GridRevisitMajorityTrailDenseReleaseStream.lean)
  give the handoff and the following program.
