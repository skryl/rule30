# A single defect carries through infinitely many register sites

[Follow the first eight launches](https://rule30.computer/#circuits?demo=programs&mode=digits&word=8)

Repeat the 20-bit tile `00001000111000111111` on the whole line. At
site 14 change a single 1 to 0. This **one fixed row** supplies an
infinite sequence of register positions. Each is used infinitely often.
At each position the stored bit controls a neighboring cell, and a
finite block carrying the bit controls the next digit of the register.

[Proof of the clock](../../../Rule30/Ruler.lean) · [Proof of the carries](../../../Rule30/RulerCarry.lean) ·
[Programmable variant](../../../Rule30/RulerProgram.lean) · [Replay](ruler.py)

```sh
python3 -m research ruler 8
python3 -m research ruler 4 --flip 1
python3 -m research ruler 8 --carry 2
```

## How the reader finds a digit

Use coordinates relative to the moving origin, physical site t at tick t.
Every 384 ticks the entire half-line at and to the right of the origin
recurs. The first 16 cells there spell trit 1. A trit entering the B
tiles on its left advances by one tile per twelve ticks, moving eight
physical sites left each time.

At launch k, tick 384k, find the nearest difference from the B tiles
to the left of the origin. Count from zero, so distance d means site
384k − 1 − d. Define tap i to be this distance at launch 2^i. The
first nine taps are 0, 1, 3, 5, 7, 9, 11, 14 and 17.

| Launch k | Nearest changed tap i | Distance | Digit indices visited |
| ---: | ---: | ---: | --- |
| 1 | 0 | 0 | 0 |
| 2 | 1 | 1 | 0, 1 |
| 3 | 0 | 0 | 0 |
| 4 | 2 | 3 | 0, 1, 2 |
| 6 | 1 | 1 | 0, 1 |
| 8 | 3 | 5 | 0, 1, 2, 3 |

Every positive k has the form 2^i times an odd number. Its nearest
change is precisely at tap i. At launch zero the entire left side is
made of B tiles. The tap distances are strictly increasing with
i ≤ tap i ≤ 640 × 2^i − 15. There is no precision parameter in the seed.

The moving trit passes each intact B tile. At the first changed tile
the trit is still intact and the mismatch is still in the same place
relative to the origin. This is a sequence of local comparisons on an
ordinary orbit. The certificate stops there. It does not claim that
the trit vanishes or reverses at this instant.

## What the cell writes

Let d = tap i. At launch k = 2^i m the trit reaches that tile. Set

```text
t = 384k + 12 floor(d/20) + GATE[d mod 20]
j = t − 1 − d
```

The twenty small offsets in [ruler.py](ruler.py) select ticks at which
site j+1 is zero. Site j reads 1 when m is even and 0 when it is odd.
Consequently the very next value at **that physical site** is the
left neighbor XOR the observed bit. This explains the last three
columns of the replay. Taps within one tile can be read out of index
order. Their positions and ticks are fixed by the table.

Change just site j at this tick in a diagnostic copy. That changes
both the next write at j and all later reads of this digit. Both
orbits evolve unaided following the edit. `Engine.intervention` proves
the effect at every digit and every visit.

## Carries across the whole register

Let P = 384 × 2^i. At ticks 0, P, 2P, ... consider the interval from
tap i to just before tap i+1, counting leftwards. It alternates between
two words. The bit at tap i distinguishes them. Encode the initial
word by 0 and the other word by 1. Let b be this bit and y the current
physical value at the next tap.

After P ticks, the next tap reads **y XOR b XOR c**, where c is the
change in y on the first period. This physical controlled XOR also
holds for either possible starting y and either input block when the
rest of the right context is unchanged. All cells farther left are
free. Every output tap is the source tap of the following stage.

The diagnostic `--carry 2` replaces only the source block by its other
phase. It leaves the receiver unchanged. At every odd multiple of P
the receiving bit now differs, and at every even multiple it agrees.
The same property holds starting at any later tick. This test may
change more than one bit when two taps are far apart.

## Why there is always another tap

A rightmost difference between two rows moves exactly one site right
per tick. So a shift by P that changes a bit and leaves everything to
its right unchanged keeps that property forever. Two such shifts flip
the bit twice. The next difference must be farther left. It exists
because the trit launched at time zero keeps advancing on the initial
B tiles. At every step it still differs from a B tile at offset 14.

For an input phase k, take the row at tick 384k shifted back by 384k.
It differs from the same background only within [14 − 768k, 14]. A
finite computation produces this patch. Every later observation simply
starts k launches farther along the same register cycle.

## A program in front of the reader

[RulerProgram.lean](../../../Rule30/RulerProgram.lean) allows a finite list of
[weighted trit packets](../weighted/README.md) before the first launch. The
physical row contains a single copy and has the same B background on
both sides. Each execution ends in an extra merge packet. The outgoing
trit is 2 when the program finished in state 1, and 1 otherwise.

The resulting engine also has infinitely many taps. A second timing
table reads the XOR of the outgoing trit flag and the current phase
bit. In particular on every odd visit the cell reads 1 precisely if
the original program finished in state 1. The period bound for the
general construction is exponential in program width. The tap locations
can depend on the program and its initial state.

The carries advance a predetermined clock. This construction does not
give arbitrary random access or let a high digit change a lower one.
It supplies no stationary halt detector. The programmable prefix is
restored to the same state on every invocation. Turing universality
remains open.
