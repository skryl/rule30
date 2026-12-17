# A two-site head timed by the alarm clock

[Follow five input bits](https://rule30.computer/#circuits?demo=growth&mode=cadence&word=01010&t=91) · [See the alarm](https://rule30.computer/#circuits?demo=growth&mode=cadence&word=01010&t=230)

**Cadence** runs the cyclic tag table `(ε, 01)` on all 63 input
tapes of length zero through five. The head alternates between
**sites 31 and 30**. Site 3 selects the active site, the wait to
the next contact and the write gate. The same column supplies the
halt signal. No cell changes are supplied after initialization.

Of these inputs, 49 halt. Watch site 3 every tick for `11101`.
The word occurs exactly once, ending 32 ticks after the first empty
command frame. On the other 14 inputs, the original 11-tick rhythm
continues forever. The [Lean result](../../../Rule30/QuickStopCadenceResult.lean)
covers the entire infinite future.

## How the clock selects operations

Each frame starts at tick `22j`. The first contact is at tick 3.
At a contact, the following rule finds the next one without storing
the command number.

| Site 3 | Raw head | Write | Next contact |
| ---: | --- | --- | --- |
| 0 | Site 31 | Never | 27 ticks later |
| 1 | Site 30 | Append 01 if site 30 is high | 17 ticks later |

Every nonempty command deletes its head. Contacts occur at
`22j + 3` for even j and `22j + 8` for odd j. The waiting rhythm
is `10101111100`. Its bits at offsets 3 and 8 are 0 and 1.
This synchronizes the readout. It does not establish that the bit
at site 3 physically causes the simultaneous cells at 30 or 31.

| Frame | Contact | Tape for 01010 | Operation |
| ---: | ---: | --- | --- |
| 0 | 3 | 01010 | Delete 0 |
| 22 | 30 | 1010 | Delete 1 and append 01 |
| 44 | 47 | 01001 | Delete 0 |
| 66 | 74 | 1001 | Delete 1 and append 01 |
| 88 | 91 | 00101 | Both pairs are waiting behind the last input bit |
| 110 | 118 | 0101 | Read generated 0 |
| 132 | 135 | 101 | Read generated 1 |
| 154 | 162 | 01 | Read generated 0 |
| 176 | 179 | 1 | Read generated 1 |
| 198 | 206 | ε | The clock breaks at tick 230 |

## A literal input switch with unchanged support

All four-bit inputs have the form `abcd`. Hold the first three
bits fixed and flip **only site 54** in the initial row. This
changes d. Exactly that value reaches site 30 at tick 74. The
[proof](../../../Rule30/QuickStopCadenceSwitch.lean) covers all eight
prefixes. No other support bit changes within a pair.

| b | d | Tape at tick 91 and subsequent contacts | Site 3 |
| ---: | ---: | --- | --- |
| 0 | 0 | ε | First and only alarm ends at 120 |
| 0 | 1 | 01 → 1 → 01 → 1 → … | Waiting rhythm forever |
| 1 | 0 | 01 → 1 → 01 → 1 → … | Waiting rhythm forever |
| 1 | 1 | 0101 → 101 → 0101 → 101 → … | Waiting rhythm forever |

Site 27 distinguishes the two recurring occupancies at every contact
starting at tick 91. It stays low for one pair and high for two.
The [return proof](../../../Rule30/QuickStopCadenceRepeat.lean) allows any
number of further reads and writes. The two-pair case repeats a fixed
pattern. It does not supply arbitrary writable contents at each turn.

## What the four-column reader does

The head bit and write decision are immediate. To check the **whole
queue** externally, the [decoder](../../../Rule30/QuickStopCadenceTape.lean)
uses a bounded lookahead in columns 3, 27, 30 and 31.

1. If site 3 is low now, test it again 29 ticks later. If it is
   high now, test 24 ticks later. In both cases the test is at
   frame start plus 32. A high there means the current tape is empty.
2. Otherwise read the next contact recursively. Undo an append by
   removing its last two bits, then prepend the current raw head.
3. After nine forward steps, every surviving tape is recurring.
   Site 3 chooses `01` or `1`, and site 27 tells whether to add another
   pair. Empty tapes stop the recursion earlier.

This external decoder checks the source trajectory. It does not set
cells, choose future inputs or control the physical alarm. The alarm
observer can ignore all other columns and all contact dates.

## What was precomputed

The [input table](../../../Rule30/QuickStopCadenceBook.lean) uses the fixed
[western field](../free/README.md) and sites 1 through 20 equal
to `0xa5a8e` in low-site-first order. Sites 21 through 50 contain
a 30-bit support word. Sites 51 onward contain the input in order,
one high sentinel, then zeros forever.

The support table is **trace-specific**. The search compared candidate
Rule 30 orbits with the desired finite source behavior. It selected
support words using the head sequence, the required time of the first
accepted trial on a halting input, or the required recurring class
on a live input. All four-bit prefixes were then checked in pairs,
requiring the same support for either choice of the fourth bit.
Other inputs can change support. For example, the first head is
already read at site 31 on tick 3, before site 51 can affect it.

The search used a packed AVX512 candidate filter. Exact replay and
kernel proofs check every selected row independently of that filter.
The 61-cell patch includes sites −4 through 56. A general compiler
cannot rely on a precomputed answer for an arbitrary input. This
finite family leaves unbounded growth and universality open.

## Checks

```sh
lake build Rule30.QuickStopCadenceResult
python -m research quick_stop_cadence
python -m research quick_stop_cadence --word 01010
python -m research quick_stop_cadence --word 0101 --turns 100
python -m unittest discover -s tests -p test_quick_stop_cadence.py -v
```

The [raw replay](quick_stop_cadence.py) checks finite prefixes.
[Contact timing](../../../Rule30/QuickStopCadenceContact.lean),
[step certificates](../../../Rule30/QuickStopCadenceCheck.lean),
[periodic returns](../../../Rule30/QuickStopCadenceLoop.lean),
[encoding](../../../Rule30/QuickStopCadenceCode.lean) and
[alarm timing](../../../Rule30/QuickStopCadenceTime.lean) provide the
corresponding all-time guarantees.
