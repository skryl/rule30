# A physical selector for all three Triad children

For a finite train of [Triad](../../penta/triad/README.md) input tokens, one
ordinary Rule 30 orbit computes the carried Boolean state, all three
child slots of each token and its halt indication. The period-143 west
and blank east are fixed. The positions of the output cells are known
in advance. A second circuit has the same behavior when supplied the
input bits one at a time by external assignments.

**The next pass is open.** The installed circuit only handles the
supplied train. It has no automatic delivery of the generated children
to subsequent visits. The second circuit has an input pin but needs
an external source. Both report at scheduled moving cells.

## Four rounds per answer

Each query supplies three bits x, y and z, encoded as four successive
input bits **x y x z**. On entry the second register holds q. The
answer is x for q = 0 and y for q = 1. The returned second register is
q XOR y XOR z. The previous first register can have either value.

| Implementation | Four gate tables | Input mechanism | Answer |
| --- | --- | --- | --- |
| Installed | 5343 | [Mask](../mask/README.md) bit on each command | Third command |
| Supplied | 5316 | [Tap](../tap/README.md) assignment after reading each command | Fourth command before assignment |

Each hex digit gives the truth table in order 00, 01, 10, 11,
low bit first. The register executes the selection on the orbit.
The gate schedules never depend on the input or the carry. Setting
z = y leaves the carry intact, permitting any number of queries.

## Each input token

1. Choose any test on a particular child, for example whether child
   two is a specific counter token. Install the truth of this test
   under each possible entry carry as x and y, with z = y. The choices
   come from the fixed local transition table and this token alone.
2. Repeat for all tests. A [finite panel](../../../Rule30/MarchChoicePanel.lean)
   uses a separate test per possible token at each of the three
   positions, including the transparent blank. This specifies the
   whole padded successor train in order.
3. Finish with x = alert, y = 0 and z = toggle, using the two
   functions of the current token in [Triad](../../../Rule30/PentaTriadProgram.lean).
   The answer is alert AND NOT q. The returned carry is q XOR toggle.
   No other register, sweep marker or end-of-train calculation is
   necessary for this indication.

At query k, counting from zero, the installed answer is the literal
site −991 − 1372k at tick 2166 + 2992k. The supplied version uses
site −305 − 343i at tick 670 + 748i for command i. Its answer comes
from i = 4k + 3. Only the latter version assigns cells.

## Verification

[Logic](../../../Rule30/MarchChoice.lean) and the [clock](../../../Rule30/MarchChoiceClock.lean)
prove selection and carry restoration. [Physical](../../../Rule30/MarchChoicePhysical.lean)
relates both realizations to generated commands.
[Child](../../../Rule30/MarchChoiceChild.lean), [Visit](../../../Rule30/MarchChoiceVisit.lean)
and [Result](../../../Rule30/MarchChoiceResult.lean) compose arbitrary probe lists,
transmit the state between visits and identify the outputs.

The [replay](march_choice.py) and [tests](../../../tests/python/march/test_march_choice.py)
cover small queries, including decrement, halt and blank cases.
They omit the full panel.

```sh
python3 -m unittest discover -s tests -p 'test_march_choice.py'
```
