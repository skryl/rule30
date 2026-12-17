# Nine physical outputs with a constant slot length

For the new [Swift addressing scheme](../../../Rule30/PentaTollSwiftNine.lean),
a single receipt occupies 54 Pitch blocks, or 2,106 ordinary ticks.
The western program holds the header, phase toggle and ternary routing
digit for each slot. The number of blocks in a slot is independent of
the source alphabet. The data and report readers each take one sample
every 234 ticks. All nine data samples, including the zeros, go down
one **external** return line.

## Raw circuit

Write coordinates relative to a slot starting at tick 0 with input
`b` at site −1 and phase `q` at site 2. For each k from 0 to 8,

| Field | Tick | Site |
|---|---:|---:|
| Data | 234k + 86 | −108k − 37 |
| Report | 234k + 125 | −108k − 55 |

The next slot starts at tick 2,106 translated 972 sites west.
Its input is low and its phase is q XOR (b AND toggle). Every intermediate
input at tick 39i and site −18i−1, for 0 < i < 54, is low. The output
bits are zero unless b is high. For high b and digit r, only locations
r, r+3 and r+6 can be high.

| Header | q = 0 | q = 1 |
|---|---|---|
| skip | 000 | 000 |
| oneLow | 001 | 000 |
| oneHigh | 000 | 010 |
| choose | 001 | 010 |
| triple | 111 | 111 |
| stop | 001 | 001 |

Only a stop with b high and q low raises a report. It appears at k = 0.

[Radix.recipes](../../../Rule30/DrumPitchLogicNine.lean) checks each path on
all four inputs by kernel reduction. The recipes use the existing
[18-operation table](../../../Rule30/DrumPitchLogicTable.lean). Each starts
with door 0, followed by 53 five-bit indices, least significant first.
The program enters the next door with the remaining control tape intact.
The result holds for an arbitrary continuation beyond the packet.

## Encoding and external return

Take P to be the period of the Swift address code. The control card
at slot j uses its static label and trit. For an initial word of L
tokens, token i is placed at P(L+i) + root(token i). A data bit at
group k of slot j is copied to slot P + 9j + k. After the preload,
every single lamp has that prescribed destination. The three eligible
positions already implement the Swift child addresses. The proof uses
their labels to establish FIFO order. The copier sees only raw bits.

[Ray](../../../Rule30/DrumPitchLogicNineRay.lean) encodes initial highs in a
finite eastern word. At slot j read site 570j−1 on tick 564j. This
point and the input contact share the same left-moving light ray.
The leftmost ancestor is 6j−1. For j > 0 the ancestry starts at or
beyond site 5. Choose these ancestors from largest to smallest.
Left permutivity fixes each bit without changing any later sample.
Beyond the packet the entire backward cone is blank. Slot zero is
low at the door. [Input](../../../Rule30/DrumPitchLogicNineInput.lean)
uses spatial period extraction on the returned western stock and
appends the east word. The two exterior periods are fixed for a
fixed interpreter. The patch uses 12PL eastern cells. This is a
computability result with very large constants.

[Film](../../../Rule30/DrumPitchLogicNineFilm.lean) supplies the input to each
slot by taking the OR of the eastern sample and the returned data
lamp, using zero before the first return. A high sets site −972j−1
on tick 2106j. This is the only external change. The report samples
at tick 234i+125 and site −108i−55 still move. A shared light ray
does not prove unobstructed delivery along it.

## Checks

Run `make all` and then

```sh
python3 -m unittest discover -s tests -p 'test_drum_pitch_logic_nine.py' -v
python3 -m research drum_pitch_logic_nine --x 1 --visits 125
```

The tests exercise the 144 card/input combinations as ordinary
single-slot orbits. The assisted multi-slot tests insert measured
bits and verify the pin state before every change. The transfer
example uses sparse integer dates and the measured transition table.
It reports on visits 78 through 124, numbered from zero. Those dates
are far beyond any direct replay. Neither the sparse test nor the
assisted one establishes autonomous return.
