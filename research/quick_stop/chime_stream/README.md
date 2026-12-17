# A reserved write among unbounded ordinary writes

Use the same **ε, 11, 100** cyclic tag program and stationary clock
as [Chime](../chime/README.md). Begin with **0b**. Either leave it
at that or add a blank triple 000 and a nonempty payload of triples
x00. Each x is a separate input bit.

* A one at phase one selects **11**, the reserved marker. It first
  appears on the logical queue immediately after the marked append.
* If b is zero and the payload contains any one, the machine writes
  **100** at arbitrarily large command indices and physical ticks.
  No queue ever contains **11**. The site 3 clock keeps its original
  rhythm forever. An all-zero input eventually empties.
* If b is one, the marked write begins at tick 6. A local warning
  completes at tick 649, operand 39 launches at 660 and the clock
  breaks at 692. Changing the writer at site 77 at tick 6 suppresses
  every clock break and spatial alarm.

The [proof of the equivalence](../../../Rule30/QuickStopChimeStreamResult.lean)
covers every input length. Existence of a raw marked command,
existence of an adjacent pair on a command tape, existence of a
warning and permanent loss of the site 3 rhythm are equivalent.

## When the reserved pair can be the cause

Let L be the number of tape bits after 0b. On b = 1 the write
finishes at tick **10 + 96 × 2ᴸ**.

| Payload | Command starts | Pair appears on next queue | Clock breaks |
| --- | ---: | ---: | ---: |
| Empty | 6 | 106 | 692 |
| One free bit | 6 | 6154 | 692 |
| Two free bits | 6 | 49162 | 692 |

On the empty payload, the entire installation is exactly the earlier
[generated-pair example](../chime/README.md). Changing either
generated data tap prevents every break.

On nonempty payloads, the oscillator breaks while the command is
still running. The completed pair is too late to have caused this
break. Only the writer has the early veto here. The timing proof
rules out interpreting the unbounded extension as receipt of a
completed, arbitrarily delayed pair.

## Physical placement and readers

Keep the Chime patch, which ends at site 77. When there is a
payload, put the blank triple and payload triples starting at site
4096. Follow this data by three high bits and a zero tail. The
west is the same period-143 background. Changing b alters only
site 71. Every payload bit also has just one literal input site.

A rightmost-one delimiter and the initial data determine the
moving readers. The full reader takes its program from the
rightmost **11100**. The near reader takes it at moving sites
75 through 79. Both use the binary initial age of the entire
tape. They agree on all parses through the writer, including its
duration. The near reader's writer is the physical cell at site
77 at tick 6. The full reader stays valid at every command,
including arbitrarily many ordinary writes.

The stationary detector has no moving reader or externally
supplied timing. On an unmarked input its receiver reaches a
state permanently insensitive to the east by tick 440.
Thus its continued silence through all later 100 writes does
not require renewed discrimination of those writes.

## Checks

Import [QuickStopChimeStreamResult](../../../Rule30/QuickStopChimeStreamResult.lean).
The namespace is `Rule30.Quick.Stop.Free.Port.Chime.Stream`.

| Theorems | Checked property |
| --- | --- |
| `reserved`, `silent`, `more` | First appearance of 11 and indefinitely many ordinary writes |
| `bare`, `switch`, `decoded`, `encoded` | Finite placement, control cell and payload recovery |
| `loaded`, `parse`, `writers`, `completed` | Raw program, first two commands and exact resulting tape |
| `tick`, `timing`, `later` | Completion time and causal limitation |
| `link`, `writes`, `writerVeto`, `cue` | Every-tick clock outcome, controls and physical comparison |

~~~sh
python3 -m research quick_stop_chime_stream 101
python3 -m unittest discover -s tests -p 'test_quick_stop_chime*.py'
lake build Rule30.QuickStopChimeStreamResult
~~~

The Python check samples the moving headers, writer, precursor
and oscillator. Its long command lists use the external binary
age formula. The unbounded orbit guarantees come from Lean.
