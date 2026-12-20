# A three-way pop and a finite test for control regeneration

The five-rule Bobbin source can read the first bit, consume it, and
push any chosen word onto a second stack. When the first stack is
empty the same program can transfer the second stack into its place,
or clear the computation if the second stack is empty too. There is
no stack-size parameter, precomputed transfer point or separate end
marker in either stack.

[Lean verifies all three local operations](../../../Rule30/BobbinLogicReturnCallsBase25Local.lean).
It also proves that a finite set of word equations is sufficient for
[unbounded cyclic-tag simulation](../../../Rule30/BobbinLogicReturnCallsBase25Tag.lean).
The missing object is a set of controllers that **returns to itself**
under those operations. The local compiler can print arbitrary
specified successor words, which still have to be supplied when
compiling. The results concern the five-rule source. Rule 30
universality remains open.

## Why a bit and the empty case can share a detector

Use the same active block U = `313231323323` as in the
[earlier base-25 pop](Base25.md). Change the starting cursor to 0
and encode zero by 5 and one by 4. The low digit comes first.
The input `10` therefore contains 4 + 25 × 5 = 129 copies of U.
The first control sees the following cursor histories at the same
sweep positions in all three cases.

| Case | Leading blocks | First six phases | Phases 23 through 28 |
| --- | ---: | --- | --- |
| Zero | 5 U | `024014` | `031120` |
| One | 4 U | `334412` | `232120` |
| Empty | None | `024014` | `303413` |

One differs immediately. Zero and empty share **all 22 initial
phases**. On zero the first division has changed five copies of U
into `013403`. Its two threes advance the next cursor by two, so the
second selector can distinguish zero from empty. The two selectors
[reuse the same two signals](../../../Rule30/BobbinLogicReturnCallsBase25Pulse.lean),
`103010` and `401011`, and the same ten packets. Each signal preserves
a passive high 2. A [sixteen-sweep interval](../../../Rule30/BobbinLogicReturnCallsBase25Select.lean)
separates the selectors. The controls can print an independently
chosen word for each of the three cases after sweep 28.

## Two live stacks

```text
    active Uⁿ        middle word       passive 2ᵐ       last word
        │                 │                │                │
        ├── bit signal ──►├─ push signal ─►├─ same signal ─►│
        │                 │                │                │
     Uⁿ′             next middle       2ᵐ′              next last
```

A pending word y has m equal to the base-25 value of reverse(y).
To append w the [push circuit](../../../Rule30/BobbinLogicReturnCallsBase25Pair.lean)
multiplies m by 25 to the power |w| and deposits the value of
reverse(w). The active group U²⁵ has become U, preserving the
incoming phase at every sweep. The active data can wait any even
number of extra sweeps just before the last update, so appendants
can be arbitrarily long.

On empty, the controller instead chooses a 41-sweep history that
turns each passive 2 into U. The new active word is reverse(y).
A finite-state transducer can process this reversed word directly.
For a cyclic tag system, one extra pass copies each bit to pending
and reverses again, restoring FIFO order without advancing the
program. With both stacks empty the controls can erase themselves.

## What counts as a complete controller

[Switch.Machine](../../../Rule30/BobbinLogicReturnCallsBase25Machine.lean)
has a state-dependent output word and next state for each input bit,
and a new state when reversing. To certify such a machine, give each
state a controller pair for each possible value of the pending-empty
flag. Each pair has three [finite checks](../../../Rule30/BobbinLogicReturnCallsBase25Law.lean).

* Each arm can have its own duration and histories. The checker verifies
  ordinary phase closure, head consumption and the 25-to-1 transfer.
* With pending data, one high must multiply by the required factor
  or become an active U. The two controls may share the deposit.
  With no pending data the controls can be treated as a single word.
* Controller outputs may differ literally if one subsequent sweep
  has the same effect in every context. Checkpoints move one ordinary
  sweep later to account for that difference.

[Switch.verified](../../../Rule30/BobbinLogicReturnCallsBase25Binary.lean)
applies once the table covers every state and passes the checks. One
installed binary tape then exhausts exactly when the transducer reaches
two empty stacks. There is no horizon or assumption that it halts.
[Switch.Tag.verified](../../../Rule30/BobbinLogicReturnCallsBase25Tag.lean)
specializes this result to a scan state and an echo state per cyclic
tag position. No passing cyclic table is known.

## Replay the local operations

The examples use a single prepared call and two marker words in
place of the next program. The Python replay executes the five binary
appendants on a graph of repeated substrings, then checks all high
positions and the final cursor.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_base25_switch --front 10 --pending 01 --appendants '' 1
python -m research.bobbin.logic_return.bobbin_logic_return_base25_switch --front 00 --pending 01 --appendants '' 1
python -m research.bobbin.logic_return.bobbin_logic_return_base25_switch --front '' --pending 01 --appendants '' 1
python -m research.bobbin.logic_return.bobbin_logic_return_base25_switch --front '' --pending '' --empty --appendants '' 1
python -m unittest tests.python.bobbin.test_bobbin_logic_return_base25_switch
lake build Rule30.BobbinLogicReturnCallsBase25Tag
```

| Front | Pending | Final front | Final pending | Sweeps | Binary commands |
| --- | --- | --- | --- | ---: | ---: |
| 10 | 01 | 0 | 011 | 103 | 14,601,482,641 |
| 00 | 01 | 0 | 01 | 103 | 19,796,577,996 |
| Empty | 01 | 10 | Empty | 103 | 19,795,199,020 |
| Empty | Empty | Empty | Empty | 103 | 19,793,689,320 |

[Binary replay](bobbin_logic_return_base25_switch.py) ·
[Active path and padding](../../../Rule30/BobbinLogicReturnCallsBase25Switch.lean)
