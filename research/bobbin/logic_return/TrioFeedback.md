# A growing field chooses a continuation through the rear cursor

A 17-label word can remain unchanged while five-rule Bobbin runs
other arithmetic. Then a computed digit either preserves the word
or expands it to 57 labels. A single fixed suffix can use that
difference to choose **any two successor texts**. The 19-sweep
read consumes the field and leaves the chosen text at rear cursor zero.

The [source proof](../../../Rule30/BobbinLogicTailTrioEvent.lean)
starts with the same schedule, field and suffix on two inputs.
Changing the initial unary operand by five units changes the program
delivered at sweep 319.

| Arithmetic | Interior length after write | Final high labels | Initial bits | Binary commands |
|---|---:|---|---:|---:|
| 8 → 3 → 1 | 17 | `0011` | 243,372,875,815 | 23,887,069,771,460 |
| 3 → 1 → 3 | 57 | `213` | 243,372,875,640 | 23,887,086,016,505 |

The [exact replay](bobbin_logic_return_tail_trio_feedback.py) applies
the five original binary appendants on one queue. Sharing repeated
substrings keeps the literal input and intermediate queues tractable.
It checks every final high and the final rear cursor. The lengths
above count the full unshared queues at installation.

## Writing the marker

The two arithmetic calls use the [same table](TrioSchedule.md).
The third removes the remaining low digit and leaves no unary units.
The interior was present from the start. It passes either ordinary
arithmetic history unchanged, including any mixture of them.

The [marker proof](../../../Rule30/BobbinLogicTailTrioFeedback.lean)
uses the two sides of a [stored-bit cell](TrioDispatch.md). The
interior and both sides after the write are as follows.

| Low digit | Left | Interior | Right |
|---|---|---|---|
| 1 | 0 | 22222022202020200 | 2 |
| 3 | 3331 | 332333133233343313323334334334331332332334333433343313331 | 332 |

The initial spelling is the first row. Without an interior, the
two pairs of sides have identical one-sweep profiles. The distinction
in this read depends on the word between them.

## Turning a phase mismatch into a signal

At the start of readout the marker leads the queue. It sees phase
zero and both variants leave zero. The first sweep of the suffix
sets the next phase to 2. On that sweep the long marker leaves 1
and the short marker leaves 2. A fixed word now takes the following
seven phases to pulses 1 and 2 of the Trio selector. A 24-label
word following the selector steers its output back to the required
rear phases. The table gives the two full histories at the marker
and the first part of each history seen at the suffix.

| Low digit | At marker | At suffix | At selector after one initial sweep |
|---|---|---|---|
| 3 | 0211403341410311000 | 011133000… | 1123300 |
| 1 | 0220333212021140100 | 022201004… | 2230100 |

These histories are proved from the whole queue. They close by
deleting the first phase and appending zero, so no phases are
supplied during execution. By sweep 19 both marker variants have
disappeared. The selected branch can emit a full new controller.
Choosing a blank text versus a permanent high gives an exact
all-time source exhaustion test.

The suffix is used up by this decision. The preceding arithmetic
schedule has a finite length. A recurring decision mechanism and
a physical Rule 30 halt signal remain open.

~~~sh
lake build Rule30.BobbinLogicTailTrioEvent
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_trio_feedback
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_feedback --operand 8
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_feedback --operand 3
~~~
