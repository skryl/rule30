# A reserved 11 write breaks the clock

On tape **01** a cyclic tag machine writes **11** at runtime.
The two generated bits are physically high at sites **176 and 172**
at tick **106**. Changing either one then keeps the site 3 clock
running forever. On the unmodified orbit the clock first breaks
at tick **692**.

There is also a rescue test. On another copy, invert just the
writer at tick 6. The clock now keeps running forever. If one
restores the missing generated bit at tick 106, the clock breaks
at tick **736** through a different operand.

## From the command to the clock

Start at phase zero with the three rules **ε, 11, 100**. A one
at phase one is the marked writer. All other outputs lack the
reserved pair. Each command removes one symbol, appends its rule
on a one and advances the phase.

| Tick | What happens on the 01 orbit |
| ---: | --- |
| 0 | Read the initial zero at site 73. The second symbol is high at site 71. |
| 6 | The moving reader sees the remaining one at site 77, physically low. It selects 11. The two destination taps are both low. |
| 106 | The resulting tape is exactly 11. The two destination taps are both high. |
| 649 | The [sliding warning](../free_look/README.md) completes. Site 25 is low. |
| 660 | The [receiver](../free/README.md) first accepts an operand, 39. |
| 692 | An extra high at site 3 completes 11101. Every subsequent block of 45 samples contains an eleven-step disagreement. |

A moving coordinate i at tick t refers to physical site i+t.
The two destination taps are at moving coordinates 70 and 66,
in that logical order. They are four cells apart. The program
header at moving sites 75 through 79 reads **11100** at every
even tick. The [binary reader](../binary/README.md) uses
two physical ticks per unit of age. The reader certifies the
commands on the orbit. The stationary oscillator receives no
external inputs or timing information.

There is a separate calibration check on the same ordinary orbit.
At command index two, all four possible two-bit tapes have literal
values on those same taps.

| Two-bit tape | Matching tick | Physical pair |
| --- | ---: | --- |
| 00 | 58 | 00 |
| 10 | 74 | 10 |
| 01 | 90 | 01 |
| 11 | 106 | 11 |

Only the last date is reached by the actual command sequence.

## Change the writer or the generated bits

Each row below begins with a fresh copy. The four outcome columns
give the first break under the indicated assignment at sites 176
and 172 at tick 106. A dash means the original eleven-step rhythm
continues forever. Bold outcomes use the naturally received pair.

| History before assignment | Received | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- | --- |
| 01, ordinary writer | 11 | — | — | — | **692** |
| 01, site 77 inverted at tick 6 | 01 | — | **—** | — | 736 |
| 00, no writer | 01 | — | **—** | — | — |

On the first two histories a break occurs **if and only if** both
generated sites are high. On the second history only site 176
needs restoring. A warning at tick 693 then has site 25 high.
The receiver accepts 125 at tick 704.

On tape 00 the second zero is consumed and the tape is empty by
tick 18. Forcing the very same pair at the same sites and tick
cannot activate the clock. The state surrounding the two sites
matters. In particular these results do not give a context-free
detector for 11 on arbitrary Queue runs. The ordinary command
proofs apply to unedited runs. Diagnostic edits may invalidate
the moving parse.

## Placement and scope

Use the usual period-143 western background and zeros on the east.
The following integer packs the patch with site 1 as its low bit.

~~~python
z = 0x3CC2A5A8E | ((0x72809869A9 | (b << 32)) << 38)
~~~

Here b is the second input bit. Its only effect on the initial row
is to set site 71. A finite search selected the shared strip and
header. No candidate dates or stopping verdicts are installed.
The generated-pair transfer is proved for a particular command
at one fixed time. A transfer at arbitrary runtime remains open.

## Verification

Import [QuickStopChimeAbsent](../../../Rule30/QuickStopChimeAbsent.lean).
The namespace is `Rule30.Quick.Stop.Free.Port.Chime`.

| Theorems | Scope |
| --- | --- |
| `read`, `taps`, `last`, `initial`, `writer` | Header, tap positions, unique parses and command durations |
| `first`, `literal`, `generated` | Marked command, four calibrations and actual appended bits |
| `ordinary`, `writerAt`, `pairAt`, `bits`, `pairData`, `outside` | Exact diagnostic histories and positions |
| `truth`, `decision`, `intact`, `permanent` | Eight assignments on both histories of 01, including all-time silence |
| `warning`, `receipt`, `port`, `loss`, `direct` | Warning, operand, trigger triple and break |
| `off`, `absentPair`, `insufficient` | Every pair assignment on the unmarked 00 input |

~~~sh
python3 -m research quick_stop_chime --edits
python3 -m unittest discover -s tests -p test_quick_stop_chime.py
lake build Rule30.QuickStopChimeAbsent
~~~
