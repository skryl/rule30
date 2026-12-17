# Two independent Bobbin sites and a generated head that controls the next append

Use the original [Bobbin](../../forward_loom_bobbin/overview/README.md) cyclic program
`(10000,00100,01000,0,00110)` on the binary input `0ab00`. Only sites
162 and 158 of the initial Rule 30 row vary. After a 346-tick opening,
one recurring five-command western tape implements every individual
source command. Eight adjacent cells suffice to recover the current
queue, including its length. The third of those cells is the literal
head, low also on the empty tape.

| a | b | Input | Queue at command 5 | Later behavior |
| --- | --- | --- | --- | --- |
| 0 | 0 | 00000 | empty | Stays empty |
| 1 | 0 | X = 01000 | Y | X, Y alternate |
| 0 | 1 | Y = 00100 | X | Y, X alternate |
| 1 | 1 | 01100 | YX | XX, XY, YY, YX repeat |

Each column of later records is five commands apart. For `01100`,
the two high heads write both daughters, giving `100` followed by Y
at command 2 and `00` followed by YX at command 3. At command 12
the queue has 13 bits. A generated high in one record can now trigger
an append **behind** the other record. All four orbits run without
interventions.

## A single change in flight

Start with X. Its high appends Y, which reaches the front of the
queue at command 5. At command 7 the remaining tape is `100`.
At physical tick **140358**, site **174** is that generated high.
The ordinary return leaves the two older zeros followed by X.
Clear that site alone and the very same landing leaves just the
two zeros. At command 10 the ordinary run is back at X while
the edited run is empty. From then on the ordinary run has no
empty detections and the edited run has one each visit. The
comparison is valid at any later lap, replacing 140358 by
`140358 + 176036m`.

[BraidCut](../../../Rule30/TagRelayApexBraidCut.lean) checks the row
difference and the actual edited packet, restoration of the western
continuation and both post-append contents.
[BraidRun](../../../Rule30/TagRelayApexBraidRun.lean) proves the contrasting
unclocked observations using the [Apex beacon](../beacon/README.md).
Its sparse and dense tests both use just column −884. On the
ordinary trajectory, starting observation after the 346-tick
opening, matches occur exactly 2109 ticks after each empty visit.
On the edited trajectory that statement resumes at the command-10
boundary, or the corresponding boundary in the selected later lap.

## The opening and the recurring keys

At the aperture, increasing sites 156 through 162 read `01b110a`.
The western plate is key 12467 of width 19 for ten ticks and 21
copies of the 16-tick spin 612993. All four outcomes have one
western trace. The eastern tail past 162 is arbitrary.
[BraidPort](../../../Rule30/TagRelayApexBraidPort.lean) also takes the same
word from a prior eastbound launch at tick 12532. That theorem is
conditional on the arriving word. The raw replay produces all four
words from four 17-site patches following a common phase-5 packet.
The two-site input theorem uses the aperture directly.

Each subsequent command uses the [Apex](../overview/README.md)
38-cell receiver followed by two 19-bit keys from the table,
234614, 5467 and 13 spins. The extra spins below restore the
original register at the original sites.

| Cursor | First key | Second key | Extra spins | Ticks | Head offset in ticks | Head site |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 328834 | 7169 | 9 | 17466 | 17062 | 174 |
| 1 | 248087 | 7169 | 9 | 17466 | 17062 | 174 |
| 2 | 319352 | 523775 | 9 | 17466 | 17062 | 174 |
| 3 | 17382 | 70467 | 12 | 17724 | 17272 | 195 |
| 4 | 264234 | 70467 | 14 | 17896 | 17412 | 209 |

The return period of the control is 88018 ticks. The input never
chooses the key schedule. [Braid](../../../Rule30/TagRelayApexBraid.lean)
checks the five transition tables on all reachable queues.
[BraidRead](../../../Rule30/TagRelayApexBraidRead.lean) proves the actual
byte decoder and its one-command FIFO equation.
[BraidSource](../../../Rule30/TagRelayApexBraidSource.lean) proves the
record cycle. The west and east periods are common to the four
initial rows. Existence of the western period follows by a finite
bound, and the replay generates just the required light cone.

This is a closed input family with at most 13 queue bits. It does
not supply storage for arbitrary Bobbin tapes or demonstrate
nonregular behavior.

## Replay

```
python -m research tag_relay_apex_braid 11 --generated --steps 25
python -m research tag_relay_apex_braid 10
python -m research tag_relay_apex_braid 10 --clear
python -m unittest discover -s tests -p test_tag_relay_apex_braid.py
```

The generated 25-command example ends at tick 452968 with YX.
The Python checks include the four aperture paths, all 80 landing
paths, the edited path, western release, literal heads and raw
trajectory comparisons. Long trajectory tests use the native
orbit and preload executables.
