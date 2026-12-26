# A generated count selects the next instruction

A unary string in the five-rule FIFO can grow during the decoding
of a separate operand. The number of marks at read time selects the
operation applied to that operand. The proof checks both stages on
the same binary queue with the same five appendants throughout.

## Writing and consuming the meter

In [Meter](../../../Rule30/BobbinLogicTailTrioMeter.lean) the field
starts as m copies of label 1 followed by label 2. Every three
successive visits at phase 4 leave the existing marks unchanged and
insert one new 1 before the 2. During 36 + 3t sweeps a front packet
becomes n copies of label 2 and the meter reaches m + 12 + t marks.
The extra delay t is part of the installation.

Two fixed texts surround the field. The consuming read takes ten
sweeps. These are the two accepted residue classes of the generated
count, with phase histories shown immediately before and after
the meter.

| Count | Entry | Exit | Control |
|---|---|---|---|
| 5j | 1001431320 | 1001432320 | true |
| 5j+1 | 1012124000 | 1112224000 | false |

Each block of five marks disappears and leaves the entry history
unchanged. The last zero or one marks and the final 2 select the
exit. The rear phase closes consistently around each whole queue.
The meter has disappeared and n markers remain available.

## Applying the next instruction

[MeterNext](../../../Rule30/BobbinLogicTailTrioMeterNext.lean)
uses 55 further sweeps to rebuild the controller and 500 to run
one sample instruction. At the start of that instruction both
routes have the same operand n = 5z+1. The recovered control
chooses either 3z+3 or 2z+1. The final state bit is true in both
cases.

* In `sameClock`, with t = 0, an initial 5i+3 marks selects 3z+3
  and 5i+4 marks selects 2z+1. The only change is a single extra
  mark. Both results arrive at sweep 601.
* In `blank` the initial field contains no marks. A delay of 5i+3
  selects 3z+3, and 5i+4 selects 2z+1. The generated count alone
  is read, but the two delays require different initial texts.
* In `continueWith` the same reconstruction can start a supplied
  finite sequence of instructions from the selected state.

## Letting the preceding instruction decide

[MeterFeed](../../../Rule30/BobbinLogicTailTrioMeterFeed.lean)
lets a digit extracted during arithmetic determine how many marks
to write. Both routes start with a single 2, no marks, the same
surrounding texts and the same total duration. There is no
externally supplied delay choice between the instructions.

| Input | Last twelve phases during first instruction | Marks at sweep 300 | Marks at sweep 336 | Next arithmetic result at sweep 901 |
|---|---|---:|---:|---|
| 25z+1 | 111444444444 | 3 | 15 | 6z+3 |
| 25z+3 | 444444444444 | 4 | 16 | 4z+1 |

The initial 111 leaves the single 2 unchanged. All remaining
triples write one mark each. On both routes, the first arithmetic
step gives 10z+1. The controller observes the count through its
effect on the rear phase, consumes the field in ten sweeps and
reconstructs the same 10z+1 operand with distinct control bits.
The next instruction therefore sees exactly the same digit and
quotient. Only its control selects the scale and bias.

## A second use and binary checks

With a different pair of continuations the meter instead selects
either of the [permanent clocks](TrioMotion.md). Independent
binary replays below use n = 13 and t = 0. At sweep 46 the front
markers survive. At sweep 82 the check compares the whole result
including the rear phase, after 36 more sweeps. Sharing identical
substrings reduces the memory required by the replay. The lengths
below count the full input.

| Initial marks | Read count | Initial bits | Commands | Final highs | Mode |
|---:|---:|---:|---:|---:|---|
| 3 | 15 | 1,192,390,605 | 97,708,975,840 | 1,847 | Recurring trailer |
| 4 | 16 | 1,192,390,610 | 97,716,228,254 | 169 | Growing markers |

These results are for the binary source. Neither permanent clock
yet supplies another choice of instruction. The arithmetic branch
uses a finite stock of selectors and the time of the read is fixed
in advance. A controller that generates its own release times
and a transfer to one Rule 30 trajectory remain open.

~~~sh
lake build Rule30.BobbinLogicTailTrioMeterFeed
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_trio_meter
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_meter --start 3
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_meter --start 4
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_meter --feed 31
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_meter --feed 33
~~~
