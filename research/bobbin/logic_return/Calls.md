# Reading a cell and executing a cyclic tag command

The five-rule Bobbin source can execute **one arbitrary cyclic tag
command in 12 sweeps** of its queue. It consumes the first bit, keeps
the whole remaining string and appends the current program word if the
bit was one. A sweep processes the bits present at its start. Its cost
in individual commands depends on the actual binary tape size.

A Lean compiler chains those operations for any chosen finite number
of commands. Its input is the program, the number of commands and the
initial data length. The same controls work for **all words of that
length**. Both branches are present in the initial tape. No one edits
the tape during execution. The number of prepared branches and the
physical size of their encoding can grow very rapidly.

This proves a bounded simulation in the abstract Bobbin source. The
missing part is regeneration of the control words for indefinitely
many commands, including commands that grow the queue. Getting the
corresponding result for Rule 30 also requires the physical
construction and its halt criterion.

## Where the bit goes

A high is described by the command index modulo five at which it will
be processed. These residues make up the following drawing of a
single queue. Each control word is also made of highs.

```text
         head                retained data
 C₀      b₀     C₁      b₁     C₂     …     bₙ₋₁      Cₙ
        └──┬────┘
           └─ selects one of two outputs in every gap

        data 0 = no high        data 1 = one high of residue 2
```

During a sweep, a block accepts an incoming write phase and produces
an outgoing phase and a word of new highs. Over several sweeps the
sequence of those phases is a signal. Two six-sweep signals, `001111`
and `111111`, can each pass through a control word that prints the
selected payload and erases the other payload. The signals can
continue through any number of stored bits. The other six sweeps set
up the signal and position the endpoints so the final write phase
agrees with the initial phase of the next operation.

* [Cell](../../../Rule30/BobbinLogicReturnCallsCell.lean) proves that
  a single high can be queried while preserved.
  [Bus](../../../Rule30/BobbinLogicReturnCallsBus.lean) proves the two
  selectable outputs for arbitrary payloads.
* [Wires](../../../Rule30/BobbinLogicReturnCallsWires.lean) and
  [Memory](../../../Rule30/BobbinLogicReturnCallsMemory.lean) read any
  chosen address without destroying data in 12 sweeps.
  [Edit](../../../Rule30/BobbinLogicReturnCallsEdit.lean) performs
  parallel deletions, insertions and replacements in 38 more sweeps.
  [Update](../../../Rule30/BobbinLogicReturnCallsUpdate.lean) combines
  them into a 50-sweep conditional edit.
* [Shift](../../../Rule30/BobbinLogicReturnCallsShift.lean) changes
  the head's setup phases from `0201` to `0021`. This consumes the
  head during the read. The final gap prints any selected string
  directly, so a cyclic tag step needs only 12 sweeps.
  [Tag](../../../Rule30/BobbinLogicReturnCallsTag.lean) proves
  every intermediate checkpoint and the bounded exhaustion test.

## Replaying every source command

Run these commands from the repository root.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_calls --input 10 --budget 3
python -m research.bobbin.logic_return.bobbin_logic_return_calls --input 10 --budget 7
python -m research.bobbin.logic_return.bobbin_logic_return_calls --equal 011 011
python -m unittest tests.python.bobbin.test_bobbin_logic_return_calls
```

The default cyclic table repeats `01`, the empty word and `0`. The
data follow this path.

```text
10 → 001 → 01 → 1 → 01 → 1 → 0 → empty
```

The three-step installation still has work left. Its final
continuation circulates forever to distinguish that outcome from
successful exhaustion. The seven-step installation drains. The
[replay](bobbin_logic_return_calls.py) uses a directed acyclic graph
of repeated substrings to apply the five binary appendants to the
full tape, tracking exact sizes and command indices.

| Budget | Initial binary cells | Commands processed | Sweeps | Result |
|---:|---:|---:|---:|:---|
| 3 | 19,985,629,244,820 | 61,068,096,884,041 | 36 | pending |
| 7 | 39,417,948,229,697,464,740,128,299,720 | 120,445,489,642,908,828,146,137,732,631 | 84 | drains |

The size makes this a proof of computational behavior, with little
practical speed implied by the sweep counts.

## Two independent programs

An alternative arrangement puts two separately compiled programs on
one tape. The active one emits a request containing the side and a
bit. The other survives literally until selected. One side is active
for eight sweeps per request and the other for ten. The
[stored alphabet](../../../Rule30/BobbinLogicReturnCalls.lean),
[receiver](../../../Rule30/BobbinLogicReturnCallsReceiver.lean)
and [selector](../../../Rule30/BobbinLogicReturnCallsSwitch.lean)
implement this exchange. [Pair](../../../Rule30/BobbinLogicReturnCallsPair.lean)
connects arbitrary local transition laws satisfying those interfaces
to all binary checkpoints. [Halt](../../../Rule30/BobbinLogicReturnCallsHalt.lean)
proves that exhaustion means the absence of both a pending call and
unconsumed programs.

[Plan](../../../Rule30/BobbinLogicReturnCallsPlan.lean) instantiates
this interface with finite branching programs. [Equal](../../../Rule30/BobbinLogicReturnCallsEqual.lean)
compiles two arbitrary strings independently. They exchange requests
until the first mismatch or until one ends. Exhaustion occurs exactly
when the strings agree, including their lengths. For example comparing
`011` with `011` takes 64 sweeps. No common input length is needed.

## What a self-renewing driver would need

[Flow](../../../Rule30/BobbinLogicReturnCallsFlow.lean) gives local
conditions in the gaps for implementing one shift while printing its
own successor controls. [Driver](../../../Rule30/BobbinLogicReturnCallsDriver.lean)
proves that if a family of finite tapes closes under these conditions
for either next bit, a single initialization simulates the tag system
at **every** command and preserves eventual exhaustion in both
directions. This is an implication. No such family is known.

[Deadline](../../../Rule30/BobbinLogicReturnCallsDeadline.lean)
narrows this search. In this aligned layout, every interior gap must
delay its first write-phase advance until its own turn to reach the
head. It must do that for **every** intervening bit string. Thus
the first `n−1` interior gap words in a width-`n` installation must
be pairwise distinct. No fixed finite menu of gap words works at
arbitrary widths under those hypotheses. A different layout could
avoid this condition.
