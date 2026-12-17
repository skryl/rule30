# A stationary reader that writes its next control

Eight instructions share a fixed 11-tick clock. Each one rewrites a
growing word, restores the next command at the same sites and leaves
an external inverse for the complete previous state and instruction.
A fixed 12-cell pattern reports exactly when a check finds zero in
the control. The pattern is enabled throughout the computation.

One three-instruction program computes a physical selector from the
memory, reads with that selector and feeds the result into the next
write. Its left background is fixed for all inputs. A second example
uses an explicit address to select between an old operand and a
freshly written one.

## Replays

```sh
python3 -m research quick_library_pulse 0 set0 hold check --rounds 120 --periodic
python3 -m research quick_library_pulse 0x5d4 load01 hold check --rounds 2
python3 -m research quick_library_pulse 0x5d4 load00 hold check --rounds 2
```

For the first command, AVX-512 replay gives reports at ticks 121,
253, 385, 583, 748, 880, 979 and 1,276 through tick 1,320. The next
two runs report and stay silent respectively through tick 22. The
round count is the number of instructions to check. Replay samples
every monitor tick and the entire word at every issue.

## The processor

Sites −11 through −1 hold the instruction. Site 0 is the control
bit b. Memory begins at site 1. Let x be the natural number on sites
0, 1, 2, …, with site 0 least significant. Load it literally and fill
the rest of the right side with zeros. Put y = x >> 1. Write G for

```text
G(z) = z XOR ((z >> 1) OR (z >> 2)).
```

Every instruction with code c has the same whole-word rule. Apply G
eleven times to `(x << 11) OR c`. This gives the entire new x. The
sense function S(y) is bit zero after applying G eleven times to
`((y mod 512) << 12) OR 0x2a9`. Thus the sensor uses only the
first nine memory sites.

| Instruction | Code | Effect |
| --- | ---: | --- |
| hold | 0x2a8 | New control is b OR NOT S(y) |
| check | 0x2a9 | Report when b is zero. New control is (NOT b) AND S(y) |
| set1, set0 | 0x2aa, 0x2ab | Write the indicated control |
| load11, load01, load00, load10 | 0x554, 0x555, 0x556, 0x557 | Write the two indicated bits at sites 0 and 1 |

The pair of set commands has the same result above site 0.
The four loads have the same result above site 1. The hold and
check operations give opposite controls and agree at every memory
site. A high control stays high throughout any sequence of holds.

After one instruction the old highest one of a nonzero input is
11 positions farther right. Every earlier word can be recovered by
an external decoder. In particular, overwriting the control and
the first memory cell leaves an exact record elsewhere in the row.

## A recurring computed selection

Repeat **set0, hold, check** forever. Every 33 ticks the following
laws apply to the current word x, including after earlier reports.

1. At tick 11 the control is zero. Site 1 holds a computed bit a.
   Let r be the new word starting at site 2.
2. At tick 22 site 0 holds the complement of entry a of the pair
   `[S(2r), S(2r+1)]`. These are the two possible sensor responses
   with the same upper data. Only the selected response is needed
   on the physical orbit.
3. A report occurs exactly when the selected entry is one. The
   control then participates in the next write. Holding the memory
   fixed and changing the control changes site 11 at tick 33 and
   leaves every site above 11 unchanged. The next round uses the
   complete updated word.

All eight combinations of the two responses and the computed
address occur on ordinary inputs. For example, words 0 and 260
give the response pair 0,1 with addresses 0 and 1. The
[cycle proof](../../../Rule30/QuickLibraryPulseCycle.lean) also compares
two ordinary programs that differ at the middle instruction.
Replacing the hold by a check puts the opposite control on exactly
the same memory at tick 22, and the opposite write at site 11
at tick 33.

## An old operand or a new one

The [address proof](../../../Rule30/QuickLibraryPulseAddress.lean) uses
independent bits a, v and d. Start the word with the low 13 bits of
`0x7d4 XOR (a * 0x200) XOR (v * 0x42)`. The masks are disjoint.
Every higher bit is free. Issue **load0d, hold, check**.

| Time | Site 0 | Site 1 | Site 3 | Site 6 |
| ---: | --- | --- | --- | --- |
| 11 | 0 | d | v | a |
| 22 | NOT (if a then d else v) | | | |

The first possible report is at tick 22, and occurs exactly when the selected value is one.
The proof applies at any issue with that input prefix and instruction
sequence. The recurring three-command program above has its own
invariant. It does not require these particular 13 bits to recur.

## Physical compilation and limits

[Two protected rays](../../../Rule30/QuickLibraryPulse.lean) at the left of
an instruction let a right-to-left inverse prepare the next one
independently of the data. [The program proof](../../../Rule30/QuickLibraryPulseProgram.lean)
gives the whole-row invariant for any instruction stream. For an
eventually periodic instruction stream the prepared left side is
eventually spatially periodic. [The encoding](../../../Rule30/QuickLibraryPulseEncoding.lean)
fixes both tails and the placement of the finite input for that stream.
The Python compiler for **set0, hold, check** finds a preperiod of
75,229 cells and a period of 449,691. AVX-512 checked the unchanged
left prefix and a full period with 33 sites of extra margin after
one cycle. These sizes come from computation. Lean proves existence
of a finite preperiod and positive period.

The [monitor](../../../Rule30/QuickLibraryPulseAlarm.lean) is the low-bit-first
word **100101010100** at sites −11 through 0. A hit on the first
intermediate tick conflicts with the current command. A hit on any
of the other nine intermediate ticks would force an impossible pair
or triple in the next command. There are no hits between issues.

This establishes recurring control over a growing word and exact
observability for these programs. The instruction stream is prepared
in advance. The reachable sensor responses over unbounded runs,
general access to older logical data, and a universal source-machine
simulation remain open.
