# A shorter base-five stack operation

A new active unit, `230022`, lets the five-rule Bobbin source read a
bit and write a bit in 43 sweeps. Adding an empty-input branch brings
that to 51 sweeps. Both figures hold for arbitrarily large finite
stacks. The earlier [direct operation](Direct.md) uses 81 sweeps
for this case.

**The program is consumed.** A fixed pair of control words can provide
any prescribed pair of successors on each branch. Computing control
words that reproduce a whole machine's instruction table during its
run is still open. These results concern the abstract binary source.
An intrinsic Rule 30 alarm has its own physical requirements.

## Data and operation

Give zero the digit 1, one the digit 2, and use base five with the
front bit at the least significant position. The empty word has
value zero. For a stack x with pending output y, the initial high
residues and cursor are

```text
cursor 3
(230022) ^ value(x)    M    2 ^ value(reverse(y))    T
```

Here powers mean repetition. M and T are the middle and last
control words. On a bit b, the operation changes the front to its
tail and appends a specified binary word w(b) to y. Each branch
can have its own next M and T. The graph in
[the phase-pair search](Pressure.md) suggested this family after
the limit increased to 27 sweeps per division.

The two nonempty arms have separate pauses. One can wait after
sweep 38 on the intermediate word `01122`, the other after sweep
30 on `0101101201`. Each pair of zero phases restores these words
and leaves the entering phases intact. The residual head has already
vanished at each pause. The two arms can therefore end on any common
odd sweep from 41 onward.

In the two-way version a six-sweep selector connects the active
divider to a passive multiplier. With an empty arm the selector uses
13 sweeps. Each pushed digit needs 37 sweeps to multiply a passive
population by five, and M deposits the selected low digits. The
empty arm instead converts each passive `2` into `230022` in 21
sweeps. It starts the next scan of the reversed pending word.
When both stacks are known to be empty the continuation can clear
the source. This is a separate program choice for a known-empty
pending stack.

| Maximum bits appended | Nonempty front | Also handles empty front |
| ---: | ---: | ---: |
| 0 | 41 | 41 |
| 1 | 43 | 51 |
| 2 | 81 | 87 |
| 3 | 117 | 125 |

The sweep count is the least odd number at least 41 and at least
the selector length plus 37 times the maximum appendant length.
The number of binary commands can be much larger.

## Proof and replay

* [Short.pop and push](../../../Rule30/BobbinLogicReturnPressureShort.lean)
  check the population transforms including all pause lengths.
* [Short.ready and run](../../../Rule30/BobbinLogicReturnPressureShortGate.lean)
  join both controls on the same run and check the cursor return.
* [Short.consume, flip and stop](../../../Rule30/BobbinLogicReturnPressureShortCode.lean)
  give ordinary binary-word semantics for the operation.
* [Short.Pair.consume](../../../Rule30/BobbinLogicReturnPressureShortPair.lean)
  shortens the selector when the front is guaranteed nonempty.
* [Short.selected, selectedPair, changed and drained](../../../Rule30/BobbinLogicReturnPressureShortBinary.lean)
  use the literal five-appendant binary source and its raw command count.

The [replay](bobbin_logic_return_pressure_short.py) instantiates both
successor pairs as `4`, `04` to make them easy to check. It runs the
original five appendants on compressed words and checks every high
residue and the final cursor. Front `10` with pending `01` and an
echo instruction yields front `0` with pending `011`.

| Selector | Initial bits | Raw commands | Sweeps |
| --- | ---: | ---: | ---: |
| Two-way | 13,467,123 | 53,630,505 | 43 |
| Three-way | 6,364,192,143 | 18,180,216,160 | 51 |

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_pressure_short --pair
python3 -m research.bobbin.logic_return.bobbin_logic_return_pressure_short
python3 -m research.bobbin.logic_return.bobbin_logic_return_pressure_short --front ''
python3 -m research.bobbin.logic_return.bobbin_logic_return_pressure_short --front '' --pending '' --empty
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_pressure_short
lake build Rule30.BobbinLogicReturnPressureShortBinary
```
