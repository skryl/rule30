# Three chances on the same receiver

The [two-bit equality program](../equal/README.md) now tolerates the
loss of **any two of three signal windows** in a specific diagnostic
model. The [previous receiver](../equal_retry/README.md), aperture, input
bits and stationary clock are unchanged. Every input shares the same
western preparation. Ordinary runs have no intervention.

Let `(u, i)` be the first generated high. Follow the eastbound ray
`(u+d, i+d)`. All three active inputs have natural highs at the
same three offsets `d = 0, 548, 3257`. These offsets were found by
finite search. The natural ray repeats every 2,048 ticks. The
three selected highs are different samples of this ray.

| Input | First tick | Second tick | Third tick | Site of third high |
|---|---:|---:|---:|---:|
| 01 | 3,800 | 4,348 | 7,057 | 5,316,205 |
| 10 | 2,776 | 3,324 | 6,033 | 5,315,181 |
| 11 | 27,352 | 27,900 | 30,609 | 5,339,757 |

## What a lost window means

Split the ray at the three samples. A retained window has the
natural ray's values. A lost one has the **complement** at every
tick of the interval, making its selected high low. Inverting a
single cell at a boundary changes the ray's polarity until another
toggle. The first two windows last 548 and 2,709 ticks. The third
begins at the last sample. All cells evolve by Rule 30 between edits.

For example, `010` retains the middle window alone. The diagnostic
flips the cell at each of the three boundaries. The ordinary `111`
run makes no changes. This model does not cover arbitrary bit damage.

| Input | Any of 001, 010, 011, 100, 101, 110, 111 | 000 |
|---|---|---|
| 01 | Quiet forever | Alarm |
| 10 | Quiet forever | Alarm |
| 11 | Alarm | Quiet forever |

Input `00` has no generated head and gets no edits. It produces the
alarm. Every alarm has its first consecutive zeros ending at site 2
at tick 10,784,175. Every quiet result preserves the exact heartbeat.

## No need to insert the third high

There is an equivalent single-time loss experiment. Leave the actual
run alone through the third high. At that tick replace only the
finite wake west of it with the values from the counterfactual run
missing the first release. This realizes `001`. The third high and
every site farther east are still the ordinary orbit. Changing just
that one natural high realizes `000` and reverses the detector.
The [spatial proof](../../../Rule30/PentaEqualTrioLoss.lean) proves the same
detector history from tick zero for both descriptions.

## Proof and replay

* [Tidepool.Edit.report](../../../Rule30/FlareTidepoolSchedule.lean) transfers
  any finite schedule of toggles at source sites 19 and farther east
  through one common receiver. There is no minimum delay between edits.
* [Carrier polarity](../../../Rule30/FlareEchoWire.lean) and
  [natural highs](../../../Rule30/PentaEqualTrioSource.lean) establish which
  bits are actually changed.
* [Kernel calculations](../../../Rule30/PentaEqualTrioCompute.lean) and
  [trajectory transfer](../../../Rule30/TideTrioLane.lean) verify the 24
  active trials. [Trio.delivered](../../../Rule30/PentaEqualTrio.lean)
  compares the continuously recorded alarm with cyclic tag halting.
  The unedited empty case uses the previous verified receiver.

```sh
python -m research penta_equal_trio --installed
python -m research penta_equal_trio --installed --single
python -m unittest discover -s tests -p test_penta_equal_trio.py
```

The first two replays check the entire western aperture on 25
trajectories each. Lean extends those checks to the infinite detector
history. The general schedule theorem transfers an experiment. It
does not guarantee success for other experiments. A single receiver
for arbitrary programs at unknown halt times remains open.
