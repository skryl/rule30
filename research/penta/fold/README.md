# Reflected feedback for the Tern head

[Fold.universal](../../../Rule30/PentaFoldEnd.lean) reduces termination of a
counter program on an input to the occurrence of **111111100** at site
−7 of the receiver. [Fold.net](../../../Rule30/PentaFoldNet.lean) runs without
online scheduling. It contains two Rule 30 rows with OR ports, a
finite-state marker, and auxiliary shift registers. The marker and
registers still require their own updates outside Rule 30. The open
question is how to realize their function in one ordinary orbit.

## Source and installation

[Tern](../tern/README.md) holds its persistent bit in the phase of
eight physical cells. A visit takes T blocks of 39 ticks each.
The marker starts at x = −1. At block b it is at −18b − 1
for the contact and the read eight ticks later. It walks 18 sites
west before the next contact. Its clock counts blocks modulo T
and ticks modulo 39.

The fixed universal controller uses the same T on every input.
The initial counter data supply N initial tokens. Each is a one-hot
bundle. Seed the sender with [Cord.seed](../../../Rule30/PentaCordSeed.lean)
on the empty input. The actual input is a finite static tape of
contact bits on sites −18m − 1 for m < TN, obtained from those
bundles and [Tern.pins](../../../Rule30/PentaTernPins.lean). Its first bit
is low. [Fold.low](../../../Rule30/PentaFoldLow.lean) shows every later
contact replaces a natural zero if and only if the incoming bit is
high. Outside those contacts the data row follows ordinary Rule 30.

The only input-dependent wiring parameter is N. The reflector
lengths below use N and fixed board constants. Both the positions
of all future high bits and the date of any first alarm are unknown
at installation. All wires start empty.

## A wire that returns to a receding head

At each contact offset w the fixed board specifies a label a or a
blank. Allocate a branch for each w and child i in {0,1,2}. Ignore
the branches for blank contacts. The source offset r is
[Tern.port](../../../Rule30/PentaTernPorts.lean) for child i and label a.
For parent visit j the bit from block b must be reused in block m.

    b = Tj + r
    m = T(N + 3j + i) + w = 3b + δ
    δ = T(N + i) + w − 3r

Actual initial tapes have N ≥ 6. The bound r < T makes δ positive.
Set L = 21δ − 8. A wire is a sequence of bits indexed by integers n.
Each tick decrements every index. At time 39b + 8, the marked cell
is copied at index L + 24b. It then travels east 18 sites per 24
ticks, crosses the reflector in L ticks, and travels west one site
per tick. The [embedding](../../../Rule30/PentaFoldArc.lean) uses

    x(n) = −1 − floor(3(n−L)/4)         when n ≥ L
    x(n) = −1 + min(n, L−n)              when n < L.

Each branch uses at most three bits at any site. At n = −18m
the wire has reached the receiving position −18m − 1. Its arrival
time is exactly

    39b + 8 + 24b + L + 18m = 39m.

[Fold.sole](../../../Rule30/PentaFoldWire.lean) proves that a high can be
present at that contact only if a corresponding earlier tap was
high. [Fold.distinct](../../../Rule30/PentaFoldFan.lean) proves the three
branches and initial tape have disjoint supply. The OR operation
therefore copies just one earlier operand for each generated input.
[Fold.tick](../../../Rule30/PentaFoldMatch.lean) identifies one application of
the actual local update with the intended Tern run. Induction covers
all subsequent visits. These are constructive equalities of entire
rows at every tick.

The [Rail receiver](../input/README.md) uses the same cue to copy
the report out. If the first report is at block b, the receiver
admits it at tick 442(b+1). The marker ends at 442(b+1)+1224
exactly. Without any report the whole receiving row follows its
unperturbed periodic orbit.

## Replay and interventions

```sh
make orbit_fast
python -m research penta_fold
python -m research penta_fold --drop 3 --through 520000
python -m unittest discover -s tests -p test_penta_fold.py -v
```

The small closed three-label example uses T = 165, N = 4 and a
synthetic token string. Its lengths satisfy the same return law.
It is a transport test. The universal theorem uses the complete label
set and actual counter encoding.

| Visit | Source tick | Source site | Admission | First possible alarm end |
|---:|---:|---:|---:|---:|
| 3 | 19859 | −9163 | 225420 | 226644 |
| 7 | 45599 | −21043 | 517140 | 518364 |
| 13 | 84209 | −38863 | 954720 | 955944 |

The default replay evolves one 90090-tick sender cone, shifts the
sparse wire contents between contacts, and then evolves the receiving
cone through tick 228000, reading site −7 every tick. The first
departure from the normal rhythm and the end of the first word both
occur at 226644. The second command suppresses only the report at
visit 3. The second report now supplies the first word at 518364.
This example illustrates the separate Rail retry theorem.

The tests also suppress the child output at offset 82 in visit 1.
The positive return needed by visit 7 disappears. Visits 0 through
6 remain unchanged. Option `--local` uses the exact 39-tick return
per block instead of the whole sender cone. No replay uses the
expected child list to supply future contacts.
