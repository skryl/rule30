# One counter instruction with a permanent silence guarantee

For any finite two-counter program and any initial label and amounts,
a single Rule 30 orbit emits the full updated record. A fixed detector
at sites 192 through 208 fires if and only if the **destination**
instruction is HALT. If it fires, its first hit is at a known deadline.
For every other destination the detector stays quiet forever.

This solves detection for **one** arbitrary instruction. There is no
automatic reload of its output digits into another instruction.
In particular, later source halting is outside this equivalence.

## The signal path

Let M be the number of labels and d the number of base-six input
digits. The [instruction bus](../chain/README.md) has L = M + 2 + 3(d+1)
outputs. Put n = L + 1, T = 808(⌊(14n+1)/101⌋ + 1) and J = 198 + T.

* At tick zero the row has a 101-period left tail and a blank right
  tail. All sites below 200 − 11T − 240 follow the fixed stock. All
  sites above J + 3 are zero.
* The two test pins are J + 1 and J + 2, with a complement of the
  first pin at J + 3. [The lower preparation](../../../Rule30/TwoSixFinalPins.lean)
  can set both pins to zero when mounting the entire receiver. Only
  those three sites need to be set afterwards. As in the original bus,
  the data ports can depend on the input digits.
* The answer is the NOR at site J + 1, tick 1. For DECJZ this is
  one exactly when the tested counter is positive. After k outputs,
  it is available again at site J + 1 − 8k, tick 1 + 8k. Output k
  (numbered from zero) is read four sites above the next answer.
* At the **last** handoff, write j = J + 1 − 8L. The two candidate
  halt flags are visible at sites j − 6 for a low command and j − 11
  for a high command. In increasing site order, low bit first, the
  fourteen cells below j encode 7811 + 256·low + 8·high. Seven ticks
  later j − 7 contains the selected flag, and j − 6 is high. The
  [seven-tick truth table](../../../Rule30/TwoSixFinal.lean) checks every
  combination, including equal outcomes.
* The last tick is 1 + 8L + 7 = 8n. This fits the [guarded stationary
  receiver](../../double_tape/alarm/README.md). Its detector first fires at T − 8
  for a high flag. A low flag excludes all hits at all times.

[Final.machine](../../../Rule30/TwoSixFinalRun.lean) identifies the program label
and every digit of 2^X · 3^Y after the source step, including the case
of a program already stopped. The detector reads just the fixed word.
The observer reading the arithmetic result uses the bus schedule.

## A test with a known false positive

The [earlier four-site alarm](../alert/README.md) has a counterexample.
Label 0 decrements Y when positive and goes to HALT. At zero it returns
to itself. From (0,0) this loops forever, but the old detector sees its
first hit at tick 38. [Final.regression](../../../Rule30/TwoSixFinalLimit.lean)
proves both the old hit and permanent silence on the new installation.

[Final.edited](../../../Rule30/TwoSixFinalEdit.lean) covers one intervention at
any handoff, including the final one. The receiver and all other sites
stay in place. Previously sampled bits are unchanged, future output
bits select the alternate ports and the alarm uses that same new
command. For an edit at the first handoff the entire alternate record
is decoded. For an intermediate edit the two parts need not form one
valid instruction result.

| Edit in the example | Tick | Site | Observed record | First hit |
| --- | ---: | ---: | --- | --- |
| None | | | Label 0, digits 1, 0 | Never |
| Invert the NOR | 1 | 1815 | Label 1, digits 0, 0 | 1608 |
| Invert after all ten bits | 81 | 1735 | Label 0, digits 1, 0 | 1608 |

The forced positive branch on an empty counter is a causal test.
Its digits describe the selected arithmetic ports. They do not
encode a legal source decrement from zero.

```sh
python3 -m research two_six_final
python3 -m research two_six_final --flip 0
python3 -m research two_six_final --flip 10
python3 -m unittest discover -s tests -p 'test_two_six_final.py'
lake build Rule30.TwoSixFinalLimit
```

Python observes the entire detector at each tick through the indicated
deadline and a finite extension. The unbounded silence claim uses Lean.
