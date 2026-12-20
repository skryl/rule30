# Stationary writes, binary arithmetic and a comparison alarm

A finite Rule 30 row can add or subtract two binary words of any chosen
width. Site −19 carries one bit from one digit to the next. A final READ
can announce overflow, unsigned less-than or zero at a fixed place. The
same row can run more arithmetic after that READ.

For example, `173 + 107` over eight bits gives the low byte 24 and a
carry. The raw answer bits, earliest first, are `00011000`. The register
after each digit is `11110111`. The final READ reports a high at tick
2,400. With `107 − 173` the raw answer is `01111101`, the low byte 190,
and the final READ reports a borrow at tick 2,400.

```sh
python3 -m research.general.lamp_stop.borrow_toggle_write --add 8 173 107 --extra 1024
python3 -m research.general.lamp_stop.borrow_toggle_write --subtract 8 107 173 --extra 1024
python3 -m research.general.lamp_stop.borrow_toggle_write --script H0R1RF1H0FRR --state 1
python3 -m unittest tests.python.general.test_lamp_stop_borrow_toggle_write
```

The replay samples the detector on every tick. It also samples both digit
ports on every instruction, including any trailing READ. Only the samples
in the arithmetic block belong to the answer.

## How one command works

The [earlier register](TOGGLE.md) kept or inverted its incoming bit.
A new 24-cell intermediate word lets both incoming states reach the
same western half-line within 48 ticks, then loads either fresh value.
In a 96-tick command, call the incoming bit `g`, the reset bit `r`
and the payload `d`.

| Tick | Site | Raw value |
|---|---|---|
| 0 | −19 | g |
| 24 | −3 | g |
| 24 | −33 | r |
| 31 | −11 | g XOR (r OR d) |
| 32 | −10 | complement of the previous bit |
| 48 | −10 | g AND NOT r |
| 48 | −25 | d |
| 96 | −19 | (g AND NOT r) XOR d |

The four commands `H`, `F`, `0`, `1` have control pairs 00, 01, 10, 11.
These give all unary Boolean maps. Each 288-tick instruction wraps one
command between two holds. The fifth instruction `R` runs two flips and
a hold. Its first flip displays the value and its second restores it.

The western preparation uses the zero-input version of each command
independently. It works for both starting values. The program occupies
1,152 sites per instruction plus the 24-site register. The left exterior
alternates and the right exterior can be all zeros. The proof permits
arbitrary data east of site 0.

## How words run

The compiler scans digit pairs from low to high. Each pair chooses a
single local command. The compiler never computes a running carry or
borrow.

| Digit pair | Add | Subtract |
|---|---|---|
| 00 | Write 0 | Hold |
| 01 | Hold | Write 1 |
| 10 | Hold | Write 0 |
| 11 | Write 1 | Hold |

Each hold propagates the previous carry or borrow. Each write generates
or clears it. The transient answer at +31 or +32 appears before a write
loses the old bit. For instruction number `n` starting at zero, the sum
appears at site −10 and tick `288n + 128`. The difference appears at
site −11 and tick `288n + 127`. Both equal the XOR of the two operand
digits and the incoming register.

The compact code identifies 01 with 10 for addition and 00 with 11 for
subtraction. It takes a pair symbol per digit. The physical register has
one bit of state. The width of the supplied word and the number of
instructions are unrestricted, but the command stream is prepared in
advance. A later arbitrary write of the full answer word remains open.

## The stationary alarm

Watch sites −36 through −9 for `0010101011000111100110000100` at every
tick. The match occurs exactly 96 ticks after the start of a READ with
a high register. A reset at tick 51 of a 96-tick command can mimic the
central seven cells `0011000`. Site −12 is high then, excluding the full
match. The final checkerboard prevents all later matches.

For a single arithmetic block of width `w` followed by a READ, the only
possible report is at tick `288w + 96`. Addition reports overflow.
Subtraction with initial register zero reports `a < b`. Subtracting
zero with initial register one decrements the input and reports exactly
when that input was zero.

## Reusing the generated answer

With `--serial` each digit takes four instructions. The first two each
toggle the register according to one literal digit. Each digit is present
at site −25, at ticks +144 and +432. At tick +576 the live register itself
holds the sum or difference. The third instruction either flips that
register or writes the first operand digit. The fourth instruction
toggles only in subtraction mode. Together they leave the outgoing carry
or borrow in the register. The third instruction duplicates a local
relation between the pair and the direction, chosen when loading. The two
input sightings alone would be insufficient to describe this encoding.

A propagation digit has unequal operands in addition or equal operands
in subtraction. It makes the third instruction a flip. Site −10 at tick
+718 holds the generated answer and determines what enters the next
digit. The following two replays use the **same** initial condition.
The second introduces one diagnostic change during the run.

```sh
python3 -m research.general.lamp_stop.borrow_toggle_write --subtract 8 170 175 --serial
python3 -m research.general.lamp_stop.borrow_toggle_write --subtract 8 170 175 --serial --flip 4174 -10
```

The original answer is 251 modulo 256. The final borrow causes one
report at tick 9,312. At tick 4,174 the fourth digit is already visible
and the two words agree from that digit upward. Changing its generated
copy at site −10 suppresses the report and changes the answer to 11.
Both operand streams stay fixed.

This effect is proved for any number of remaining equal digit pairs.
When `a >> n` equals `b >> n`, the copy at `1152n + 718` contains the
comparison of the lower digits including the incoming borrow. Replacing it
with either bit selects exactly that detector outcome. Silence at every
other tick holds in both cases. On an unedited run the normal answer
feeds the next digit with no intervention.

## Lean proofs

- [The reset word and two incoming cases](../../../Rule30/LampStopBorrowToggleWrite.lean)
- [Common installation and periodic command streams](../../../Rule30/LampStopBorrowToggleWriteRun.lean)
- [Raw controls and whole-half-line erasure](../../../Rule30/LampStopBorrowToggleWriteGate.lean)
- [All-time marker exclusions](../../../Rule30/LampStopBorrowToggleWriteAlarm.lean)
- [Unary actions and conditional READ](../../../Rule30/LampStopBorrowToggleWriteScript.lean)
- [Fixed exteriors and silence after completion](../../../Rule30/LampStopBorrowToggleWriteFinite.lean)
- [The two transient digit sites](../../../Rule30/LampStopBorrowToggleWriteDigit.lean)
- [Word identities at arbitrary positions inside a program](../../../Rule30/LampStopBorrowToggleWriteMath.lean)
- [Exact overflow, comparison and zero detectors](../../../Rule30/LampStopBorrowToggleWriteCompare.lean)
- [Canonical interface after any prefix](../../../Rule30/LampStopBorrowToggleWriteSuffix.lean)
- [Silent entry for a generated register](../../../Rule30/LampStopBorrowToggleWriteEntry.lean)
- [Single-site selection of an arbitrary suffix](../../../Rule30/LampStopBorrowToggleWritePin.lean)
- [Two literal commands and transfer through a generated answer](../../../Rule30/LampStopBorrowToggleWritePair.lean)
- [Full arithmetic and all-time comparison with expanded pairs](../../../Rule30/LampStopBorrowToggleWriteSerial.lean)
- [The effect of changing any propagation digit](../../../Rule30/LampStopBorrowToggleWriteUse.lean)
