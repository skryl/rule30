# Two literal cells select a generated read and an exact stop

A 31-cell patch runs four requests on one Binary Queue program.
Only **sites 17 and 28** vary. Each copies one input symbol. No
backward preparation, input-dependent placement or launch time
enters the encoder.

Two fixed moving patterns first appear at the final generated
read and at actual exhaustion, respectively. A separate stationary
detector watches for **000 at site zero**. Its first hit comes exactly
228 ticks after exhaustion. Both productive controls stay silent on
all three tests forever.

| Input | Last generated read | First empty | Stationary 000 ends |
| --- | ---: | ---: | ---: |
| 010 | 33 | 57 | 285 |
| 011 | Never last | Never | Never |
| 0010 | Never last | Never | Never |
| 0001 | 61 | 109 | 337 |

## Encoding and execution

Use the phase-zero Canal through site zero, a blank east, and
write the following integer low bit first at sites 1 through 31.

```
0x7402469c + (second input bit << 16) + (last input bit << 27)
```

The header starts at 31. Every tick is a Binary strobe. The
cyclic table is `(10, 0)`. A low deletes the front symbol only.
A high also appends the current rule. Phases advance on both.

```
010  → 10  → 00 → 0 → ε
011  → 11  → 10 → 010 → 10 → …
0010 → 010 → 10 → 010 → 10 → …
0001 → 001 → 01 → 1 → 0 → ε
```

On 010, command 1 writes a zero behind one remaining input
symbol. The zero reaches the front at command 3. On 0001,
command 3 writes the zero and command 4 reads it. Numbering
starts at zero. The parser accepts the actual singleton and
the subsequent empty state on the moving clock. The productive
inputs both regenerate 10 every two commands from command 2.

## Two moving tests

At tick t take the word z at t + 1 through t + 25, low bit first.
Each test uses eleven current cells. Apply both at every tick
including initialization.

| First occurrence | Test |
| --- | --- |
| Last generated read | `z & 0x1816fc0 == 0x10027c0` |
| Empty command | `z & 0xab5644 == 0x830600` |

The tests share no timing input. Both may recur after a success.
Lean checks the full 16,384-tick period, every wrap and all
earlier ordinary ticks. A single delay works for both stationary
reports despite the different gap between moving events. The
first standard `0xADB` packet reaches the entrance at 284 or 336.
Every further 41-site link west adds 129 ticks.

## A one-cell veto on both successful runs

At tick 33 on a copy of 010, change site 57 from zero to one.
At tick 61 on a copy of 0001, change site 78 from zero to one.
These are physical taps 4 and 5 of the live final generated zero.
They are the only changes in the respective contact rows.

Both moving tests are now silent forever, including the changed
row. The stationary column follows its ordinary period-13 clock
forever. The pulse is suppressed even though the input pins at
initialization are unchanged. These are separate diagnostic
copies. The four ordinary runs evolve by Rule 30 alone.

## Scope

This is a bounded family of actual Binary executions with two
possible exhaustion dates and two infinite controls. Its two
input bits already determine the eventual answer by XOR. The
masks and the 31-cell constant were selected for these requests.
Neither detector is proved to recognize arbitrary tape lengths
or general cyclic tag programs.

## Verification

* [Source and recurrence](../../../Rule30/QueueDialSquare.lean)
* [Literal board, taps and packets](../../../Rule30/QueueDialSquareBoard.lean)
* [Cyclic masks](../../../Rule30/QueueDialSquareFilm.lean) and
  [exact first hits](../../../Rule30/QueueDialSquareRead.lean)
* [Stationary delay and vetoes](../../../Rule30/QueueDialSquareResult.lean)
* [Independent full-row replay](queue_dial_square.py)

```sh
lake build Rule30.QueueDialSquareResult
python3 -m unittest discover -s tests -p 'test_queue_dial_square.py'
python3 -m research queue_dial_square --full
```

Full mode compares each moving period to ordinary Rule 30 samples
for all four inputs and both diagnostic copies. The native runner
samples before a requested flip, so the replay explicitly changes
the contact cell in that one reading.
