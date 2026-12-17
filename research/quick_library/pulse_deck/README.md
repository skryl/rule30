# Both members of a pair survive a register reset

A fixed station reads a pair L,R. Its register A chooses the left bit
at zero and the right bit at one. Call the selected bit S and the
other bit U. The station stores S, clears the register and issues two
identical probes. The first recovers **U**, the value it passed over
earlier. U then decides whether the second probe passes **S**.

| Tick | Observation on the same ordinary Rule 30 orbit |
| ---: | --- |
| 8 | Sites 10, −8 and −10 hold A,L,R. |
| 11 | Site 2 holds S. |
| 26 | Sites 6,7,8 hold R,A,L. Site 2 holds S. |
| 104 | The restored register at site 2 holds S. |
| 208 | All thirteen register cells represent zero. |
| 220 | Site 12 reads U. |
| 312 | Site 2 holds U. |
| 324 | Site 12 reads U OR S. |
| 416 | Site 2 holds (NOT U) AND S. |

All eight input combinations use the same initial memory 58,330
from site 13 on. The initial address changes only the register
at sites 0 through 12. Each pair is encoded by a 104-bit card.
The observed literal values at ticks 8 and 26 are part of that
encoding. Changing a pair can change multiple initial cells.

There is also a separate test at tick 312. Replace the thirteen
register cells by either value v, leaving every other site intact.
The next register is (NOT v) AND S for every choice of A,L,R,v.
This checks the availability of S even on branches where U suppresses
it. No such replacement occurs in the ordinary execution above.

## Selecting a second pair at arbitrary depth

After tick 416, supply n intermediate cards with data bits
p₀ through pₙ₋₁. Each card supplies the pair 0,pᵢ. A live one
tests pᵢ and a zero stays zero. The resulting address is one
exactly when U is zero, S is one and all n tests are high.

At tick 104(n+4), a final pair X,Y arrives. The stored address
selects X at zero and Y at one. The following probe reads the
restored register. Changing X,Y leaves **all** initial cells from
−104(n+4) rightwards unchanged. Thus a value recovered from the
growing word controls a choice between two bits at arbitrarily
large initial distance.

One fixed 117-cell pattern checks every tick. Its only possible
reports on this finite tape are at tick 312 if U is one, and
tick 104(n+5) if the chosen final bit is one. For A,L,R = 0,1,0
with all intermediate bits high and X = 0, changing Y alone switches
between silence forever and a single report at 104(n+5).

```sh
python3 -m research quick_library_pulse_deck 10 11111 01 --diagnostic
python3 -m research quick_library_pulse_deck 10 11011 01
python3 -m unittest discover -s tests -p test_quick_library_pulse_deck.py
```

The first command reports at tick 1,040. Changing one intermediate
bit in the second command redirects the final read to X and prevents
that report.

## What holds for every card and payload

The word w occupies sites 0 and above, starting with the low bit.
The zero register has w modulo 8192 equal to 0xaa1. The one register
has prefix 0x555. Every card begins at sites −104 through −1.

| Card | Hexadecimal code | New register |
| --- | --- | --- |
| 00 | 063f021f6e4abfbcf55309eea1 | 0 |
| 01 | 2664c9a35ae40a36c9902f00ee | A |
| 10 | 9e786f515b6d507364bbd58803 | NOT A |
| 11 | 06f8d18f3670a1fe1c4bc0bf6e | 1 |
| probe | 0bfad8d984ea69f4602e960837 | (NOT A) AND site 12 at tick 12 |

Begin with `(w << 104) | code`. Apply
`G(z) = z XOR ((z >> 1) OR (z >> 2))` 104 times.
The result is the entire next word. Its last one advances 104 sites.
An explicit inverse recovers the old word and card. The mathematical
inverse certifies retention. The two probes in the table above
perform their own ordinary physical reads.

At tick 26, all five cards have the same 78 cells to the left of
the origin, with value 0x278c7aa5d9d839cbde27. Site 2 equals site 8
when site 7 is zero and equals site 6 otherwise. Site 2 holds the
opposite result at tick 91 and the restored result at tick 104.
Every allowed next card can follow immediately.

For a finite tape, each card needs at most 624 prepared cells.
The farther left exterior always alternates and the right exterior
is always blank. After the final card the alternating wall keeps
the detector quiet indefinitely. For any **fixed eventually periodic**
infinite script, a separate encoding supplies fixed periodic tails
for every input word. This includes endless repetitions of the same
probe. The finite tape and the endless script have different left
preparations.

## Proof and limits

Import [Rule30.QuickLibraryPulseDeckStream](../../../Rule30/QuickLibraryPulseDeckStream.lean).
Use the namespace `Rule30.Quick.Seven.Library.Pulse.Deck`.

* `verified`, `fixed`, `orbit`, `recover`, `recorded` and `grows`
  prove the card, whole-row and memory properties.
* `PairRead.both`, `PairRead.replaced` and `PairRead.changed`
  distinguish ordinary reads from diagnostic replacements.
* `Reach.enabled`, `Reach.addressed`, `Reach.remote`,
  `Reach.reports` and `Reach.arbitrary_delay` prove the unbounded
  family of final choices and exact report times.
* `Cap.complete` and `Cyclic.encoding` establish the two encodings.
  `scan` gives the recurring probe transition.

The kernel prefix check branches over both possible new high bits
at each tick. A bitmap merges equal high fragments only after their
low bits agree. An independent AVX-512 replay covered all 32 settings
of A,L,R,X,Y with four high intermediate bits and both replacements
at tick 312.

Arbitrary depth here refers to the prepared incoming tape. Physical
recovery from the **generated** word is proved for the two stored
values above. An unbounded collection of generated records that the
controller can revisit, change and reuse remains open.
