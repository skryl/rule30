# Direct stationary readings of five-state Rule 30 programs

For each of the five labels a fixed contiguous pattern recognizes every
return of that label. It fires **inside the original loop**, before the
signal has travelled back to the station. The loop can continue to use
its actual computed label. There are no extra test slots, closing commands
or spurious hits between launches or in the infinite future.

| Payload | Turns k | Period | First report | Leftmost site |
|---|---:|---:|---:|---:|
| Literal bit | 5 | 6201 | 1053 | −4874 |
| Five-state map | 10 | 6566 | 1118 | −4904 |
| Four-debit arithmetic on two bits | 40 | 8756 | 1508 | −5084 |

The detector lengths for labels 0 to 4 are 4450, 4439, 4444, 4440 and
4439 cells. In a stream of certified devices with a common turn count
k from 0 through 40, the left edge is −4844−6k. For zero-based loop i
the one possible date is `(5836+73*k)*i + 988+13*k`. Each detector
tests one output label, chosen independently of the compiled row.

## What is proved

The Lean namespace is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash`.

* `live` and `literal_run` cover streams of arbitrary length.
  `report` gives the finite version with no further events after the
  last output. `physical`, `specified` and `linear` give a common
  period-101 left exterior and a blank right exterior. For runtime t
  the patch has between `51*t/5+129` and `51*t/5+210` cells using integer
  division. The exterior result also permits mixed command costs.
* `ordinary` recognizes the five-state result of each prefix of any
  literal word. `command` reads its actual bits at site −249. In the
  separate intervention experiment, `substitute` and `driven` allow
  arbitrary replacements there at ticks `6201*i+533`. Every prefix then
  reports the result for the replacement word, including changes to
  consecutive bits. `unedited` recovers the autonomous orbit.
* `continuous` and `observed` read every arithmetic limb of an unlimited
  or finite sequence of fresh registers. `boundary` gives the label at
  the end of each bank. `debits` certifies the actual four successive
  writes per bit, the input word and the amount removed modulo the
  register width. For a two-bank job, `requested` reads `min(X,4)` from
  the last X limb, and `enough` proves that the last Y limb returns
  label 4 exactly when `min(X,4) ≤ Y`.

The report identifies a label, so it may recur many times in one program.
A halting application must also arrange that the selected label occurs
only at intended transitions. The arithmetic reads a new bank at each
step. Reusing unbounded updated operands remains a separate problem.

## Why the all-time test works

A match consists of 4379 cells of stock, the word `0111011`, and a
complete expanded packet. It implies a certified right-going lane.
For two such events at a small offset, stock-phase alignment leaves only
the offsets 101, 202 and 303. The first is impossible by the verified
prefix after 101 ticks. The other two contradict a marker reading four or
five ticks after a lane crossing. At larger offsets the seven-bit word
would have to occur inside periodic stock. It is absent in every phase.
The resulting exclusion radius is 4379 ticks, enough to cover the whole
interval between successive observations.

At the end of the finite tape, every one of the five phases returns
directly onto plain stock. The intermediate prefixes of the station keep
the western border intact until a free right-going lane appears.
`End.away` proves that sites at or west of −28 remain pure stock forever.
A hypothetical late hit would produce a marker 340 strides later with
the nine-bit word `010110001` in that quiet region. This word, too,
is absent at every phase.

## Checks

Build `orbit_fast` and `preload_fast` for the physical tests.

```sh
lake build Rule30.DoubleTapePentFlashArithmetic Rule30.DoubleTapePentFlashDrive
python -m unittest discover -s tests -p test_double_tape_pent_flash.py
python -m research double_tape_pent_flash 1001 --state 2
python -m research double_tape_pent_flash 1001 --state 2 --drive 0111
```

The first literal example reports labels 3, 2, 0, 0 at ticks 1053, 7254,
13455 and 19656. Setting the pin to the second word gives four label 0
events at exactly the same dates. The replay compares all five full words
on every tick through 404 ticks after the return, then checks the labels
against independent readings of the station itself.
