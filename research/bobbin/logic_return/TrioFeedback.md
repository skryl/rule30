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

## A reusable part and the position of the cut

There is a [recurrent piece](../../../Rule30/BobbinLogicTailTrioRecharge.lean)
of the expansion. The short interior `20` becomes `3323331` on
the active write. Under the four interior histories for an old and
new digit, either spelling is rewritten to the requested one. Any
number of copies can be placed just before the 17-label interior.
The theorem `rewind` proves arbitrary sequences of overwrites for the
pieces alone, provided the enclosing histories are produced.

Simply retaining the sides of the stored-bit cell conceals this
change. With k pieces, the whole cell is k + 1 copies of `02`
or k + 1 copies of `3331332`. In one sweep the two blocks have
exactly the same output and phase change at every incoming phase.
The theorem `identical` extends the equality to every nonempty
phase history.

Instead, two steering words can disappear at the end of the write.
The exposed pieces now start at `20` or `3323331`. At phase zero
their images are `10` and `32`. On the next sweep each `32`
advances the cursor by one. The theorem `controlled` starts on the
five-appendant binary queue with operand 1 or 3 and k pieces. At
sweep 102 the outcomes are as follows.

| Operand | Rear cursor | Remaining high labels |
|---|---|---|
| 1 | 0 | k copies of `20` |
| 3 | k modulo 5 | first k labels of repeating `23401` |

The steering words are consumed. Regenerating them while retaining
the exposed cut is open.

~~~sh
lake build Rule30.BobbinLogicTailTrioRecharge
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_trio_feedback
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_feedback --operand 8
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_feedback --operand 3
~~~
