# A recurring stationary branch detector

Import `Rule30.DoubleTapeStationTap`. The following names are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station`.

One fixed 308-cell word at sites −308 through −1 detects a latched
branch on **every tick**, including setup. On acceptance the same word
returns every 606 ticks indefinitely. On rejection it never occurs.
The detector, its position and its period are independent of both
counter magnitudes and the width of the arithmetic.

## Two sources

* `Tap.pulse` reads an intact Compass record of magnitude `c`. For
  `c ≥ 9n`, the test is `c = 9n`. At `n = 0` it takes four ticks to
  produce a guarded zero bit. At positive `n` the east marker travels
  for `2020n` ticks before a three-tick read. The entire lower preparation
  is common to all eligible records, including arbitrary upper tails.
  See `Tap.source.original` and `Tap.source.common`.
* `Coupled.pulse` uses a base-four operand `a < 4^(k+1)` and an
  independent geometric countdown `n`. Choose an opening `m ≤ n`.
  At each opening through `n`, the geometric bit controls subtraction
  from the operand. The final borrow at the selected opening is
  `(m = n) ∧ (a = 0)`. Every carry stage propagates the guard.
  `Coupled.arithmetic` certifies the actual written amount and
  overflow on this same orbit. `Coupled.allTime` sets `m = 0` and
  chooses sufficient width for any `a`. The alarm fires exactly when
  both inputs are zero and the tick is `Coupled.first a + 606i`.
  Changing `n` only moves the cleared geometric endpoint
  (`Coupled.preserved`).

The second source uses a lower preparation specialized to the operand,
width and selected opening. The first source supports a wait known to
be no greater than the marker distance. These results retain a live
branch and allow repeated observations. A further connection is needed
to send the branch back to both counters for an unbounded sequence
of fresh instructions.

## How the physical state persists

The two marker phases share the period-101 Compass stock. The bit at
−2 distinguishes them. Every 303 ticks a 17-bit command at −22
through −6 sends a new east marker to the same fixed location. With
word 73498 or 73499 the next bit is the NAND of the current state
and site −22. `Live.physical` handles arbitrary command streams.
The two starting rows differ only at −2. `Live.write` changes the
incoming command at −22 and preserves the subsequent supply.

Both words 73499 and 124515 toggle the register. They differ at −19.
Alternating these words gives the period-606 cycle of
`Phase.Active.detect`. The alarm includes the first command and the
low state. It can only occur on the first half of each cycle.
A nine-bit stock signature rules out off-clock matches except for a
possible 101-tick separation. Forced cells at that separation exclude
the remaining cases. `Phase.Active.source` proves that the original
row has an ultimately periodic left tail whenever it reaches this
cycle.

## Guarded receiver and causal checks

Suppose the raw bit lies at ray `o` at tick `T`, with a true guard at
`o+1`. Choose `d = Port.depth T = max(608, 13 ceil(T/8) + 4)`.
Arrange the lower half at that tick to be `Coupled.supply d p`,
relative to the bit, then translate the original row by
`o + T − 8d` via `Coupled.station`. The guard and this lower half
suffice for any higher material.

A train of zero digits copies the bit for `8d` ticks. Its 305-bit
packet then meets a polarity site at −7. Either packet high phase
works. If the bit differs from `p`, the alarm fires at
`T + 8d + 303 + 606i` for all natural `i`. Otherwise it stays silent.
The proof of `Port.Wired.clock` covers the complete prehistory. The
zero profile omits the detector fragment 7070 at every phase.
`Port.Wired.past` uses the inverse synchronization bound and
`uniqueBand` to recover enough of that profile on every earlier row.

Three distinct one-site interventions have exact consequences.

| Theorem | Edit | Effect |
| --- | --- | --- |
| `Coupled.switch.pulse` | Geometric site `15+8k+8d` at `Joint.test k m` | Changes the acceptance condition to `m < n ∧ a = 0` through the full borrow chain |
| `Coupled.Terminal.input` | Raw site `8d` at contact | Reverses acceptance with the guard and lower preparation unchanged |
| `Coupled.Terminal.header` | Site −7 after the zero train | Selects either polarity of the same packet bit |

## Replay

```sh
lake build Rule30.DoubleTapeStationTap
python3 -m unittest discover -s tests -p test_double_tape_station.py
python3 -m research double_tape_station 0 0
python3 -m research double_tape_station 0 0 --edit
```

The Python implementation builds just the light cone needed through
the requested number of checkpoints, then scans the actual word at
every tick. The default all-time depth for zero inputs is 9650.
The first three hits are 83433, 84039 and 84645. The diagnostic edit
at tick 5911 suppresses them. `--short` uses a faster 83-stage train.
This shorter train has a certified response from contact onward.
Its history before contact is checked by simulation.
