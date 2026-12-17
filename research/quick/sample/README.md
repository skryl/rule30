# An autonomous NOR register with endless sampling

Import `Rule30.QuickLifetimeSampleInput`. In `Rule30.Quick.Seven.Sampler`,
`compiler` gives one fixed encoding with ultimately periodic left background and
zero right background. For every three bits `p q r` and finite suffix `w`,
`Program` holds for the ordinary Rule 30 row. There are no external writes
or stopping time. The bound on the left period is by the number of states
of the finite driver. No small numerical period is assumed.

The positive half of the input is the integer

```
0xf3b42f1a8 | p<<6 | q<<11 | r<<30 | high<<113
```

with site 1 the low bit. Thus the three operands are literal cells 7, 12 and
31. The suffix starts at 114 in input order and ends with one true bit.
The stronger theorem `performs` permits any natural number `high`.

## Physical timing

At every epoch `s = 30 + 54*k` the previous result occupies sites 7 and 9.
The new operand is the evolving site 10 at tick `s+19`. Sites and the detector
are stationary. The following statements hold for every epoch.

* Site 7 at offsets 22 and 24 is the NOR of the two operands. At offset 54
  the same result occupies both sites 7 and 9. See `Program.gates` and `Loop`.
* The single detector `Life.late`, the word 01010111 on sites 1 through 8,
  fires exactly twice at offsets 22 and 52 for true and exactly once at
  offset 37 for false. See `Program.pulses` for the entire 54-tick window.
* For an intervention test, changing only site 10 at offset 19 to `b`
  gives the NOR with `b` at offsets 22 and 24 including the corresponding
  pulse test at 22. This comparison is local through offset 24.
* Changing only site 7 at offset 24 to `b` selects the remaining pulse at
  37 for false or 52 for true. It copies `b` into both sites at the next
  epoch and keeps the loop active indefinitely.

The first two passes have separately controlled inputs. The register starts
with `p` at tick 30, samples `q` at 49, and holds `NOR(p,q)` at 54 and 84.
The next sample is `r` at 103. Site 7 at 108 is `NOR(NOR(p,q),r)`.
Even after changing just site 7 at tick 54 to `b`, the sample at 103 remains
`r` and the result at 108 becomes `NOR(b,r)`. See `Program.alternate`.
Thereafter the theorem samples the actual evolving right word. Arbitrary
later operand streams and universal simulation remain open.

## Reproduction

The front and rear tables track sets of 16-bit prefixes, allowing either
possible next bit from the right at every step. The script reconstructs
and checks their routes. It also simulates the physical Rule 30 cones for
all eight input triples and both first-result replacements. Run from a
directory containing both Python scripts with

```
python3 -m research quick_sample --loops 128 --suffix 0xf00d27abc
```

The script imports `quick_lifetime_boxes.py`. The Lean proofs use the
kernel-checked finite certificates and do not run Python.
