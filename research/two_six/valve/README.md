# A reusable physical zero test on the stored two-counter orbit

For every finite two-counter program, input and instruction number,
`Rule30.Two.Six.Valve.actual` identifies a single Rule 30 cell whose
value is the selected register's zero predicate. The same 17-cell
header serves every instruction. Its phase at instruction entry is
constant throughout the run.

`Valve.controlled` tests causality. Set just the selector cell at
launch to either register. After 77 ordinary ticks, read the same
output site. The unchanged continuation displays the branch label
chosen by that register's zero predicate. A separate theorem,
`Valve.fork`, intervenes at the output itself and checks both futures.
The physical output is consumed in the unedited chronology as well.

An external clock still reads the current low digit, selects a launch
phase, interprets the reply and times the digit writer. The moving
strip observer uses a variable amount of space. This leaves autonomous
routing, physical arithmetic feedback and a fixed local alarm open.

## One packet with twelve settings

The rightmost one has moving coordinate 14. Read the cells from −2
through 14 as bits 0 through 16 of a natural number. Let the low
base-six digit be d with binary digits b₀,b₁,b₂. Set x to one for X
or zero for Y. The requested packet is

```
65537 + 168 b₀ + 53076 b₁ + 12288 (1−b₂) + 2 x.
```

The five terms occupy disjoint positions. Every site copies a literal,
a complemented literal or a constant. The selector occurs at just −1.
The packet contains no precomputed remainder. With this orientation
one tick maps q to `q XOR ((q >> 1) OR (q >> 2))`. No higher bits
enter because everything east of the rightmost one is blank.

| Selected register | d=0 | d=1 | d=2 | d=3 | d=4 | d=5 |
|---|---:|---:|---:|---:|---:|---:|
| X launch phase | 194 | 226 | 159 | 255 | 192 | 224 |
| Y launch phase | 130 | 162 | 95 | 63 | 128 | 32 |
| X reply | 0 | 1 | 0 | 1 | 0 | 1 |
| Y reply | 0 | 1 | 1 | 0 | 1 | 1 |

Phases are relative to the single-marker packet 65536. The header
returns after 256 ticks. At each listed phase, run 77 more ticks.
The westernmost bit of the packet, now at physical site 75 relative
to launch, tests nondivisibility by 2 or 3. On the encoding 2^X·3^Y
these are exactly the tests X=0 or Y=0. The finite table is checked
in Lean by kernel reduction. `Valve.axis` permits changing the selector
after reaching the packet.

## One seed, one continuing orbit

Start with the [invariant source lane](../rail/README.md) and prepend
five zero slots to its key. This preserves all seventeen header cells
of the marker at installation. For a raw key of J bits the resulting
patch has 28+3J cells on blank tails. Align the live tape to the original
J bits, leaving the invariant source intact.

The label and table choose the instruction. The low digit and axis
choose the launch packet. `Valve.schedule` proves that the twelve
relative delays can be reused at every instruction boundary. Every
writer stroke lasts a multiple of 256. Including the physical gate,
the reply arrives within 332 ticks.

Only the current label, instruction, digit width, end address and
elapsed time pass to the continuation. It reads the branch bit at
moving coordinate −2 on the **new** row. It has no earlier row or
copy of the old digit. The sentinel 7 starts with a one and the next
label letter 6 starts with zero. Hence the earliest aligned write at
address i must wait at least 2^i ticks, with i≥10. The continuation
waits out the rest of that interval and searches forward from there.

* `Valve.dispatch_eq` and `Valve.trace` prove agreement with every
  [live arithmetic update](../log/README.md) on this installation.
* `Valve.same_time` and `Valve.emitted` recover the earliest aligned
  destination without needing to write the arithmetic digits first.
* `Valve.single_window` and `Valve.recurring` characterize machine
  halting by acceptance of a finite right-edge window, including
  arbitrary ages and partially written records. `Valve.unbounded`
  rules out a fixed strip even given its entire time series for all
  inputs of one four-label program.
* After an intervention the destination theorem uses the same logical
  log address on both branches. Tap positions and display times can
  differ. The proof makes no claim that the edit preserves the
  previous log, invariant source or later machine trajectory.

## Reproduce

```sh
lake build Rule30.TwoSixValveSelector
python -m unittest discover -s tests -p test_two_six_valve.py
python -m research two_six_valve
python -m research two_six_valve --operation decY --max-rays 25
python -m research two_six_valve --y 1 --max-rays 27 --selector
```

Each example stores a decrement with nonzero destination 0 and zero
destination 1, followed by HALT. The executable materializes a fresh
96-cell piece of the reply row. A request outside it raises a limit
error. The period-column implementation uses exponential memory in
the ray limit.

| Input | Boot | Launch | Reply | Unedited label 1 | Edited label 0 |
|---|---:|---:|---:|---:|---:|
| DEC-X (0,0), invert output | 1,462,766 | 1,463,010 | 1,463,087 | 16,404,974 | 10,375,662 |
| DEC-Y (0,0), invert output | 1,477,694 | 1,477,794 | 1,477,871 | 10,652,734 | 12,225,598 |
| DEC-X (0,1), invert selector | 9,130,478 | 9,130,495 | 9,130,572 | 116,085,230 | 116,085,230 |

The final row gives equal display times in an executable experiment.
The selector edit makes the gate read Y, yielding zero instead of
one at distance 16. At the common display tick the six rays beginning
at logical address 21 have distances 58,60,61,64,65,67 on the original
orbit and 51,54,56,59,60,62 on the edited one. They encode respectively
the letters (6,6) and (6,7). Only the unedited display is used for the
halting claim.
