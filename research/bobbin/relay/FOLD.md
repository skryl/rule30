# A physical conjunction followed by every NAND of the five-rule fold

Two raw cells carry the operands. Any finite data word w follows in
the western program. The answer is `(p AND q) OR any(w)`. There is a
fixed horizontal alarm and a fixed single-column alarm. Either one
alone recognizes exhaustion of this family of five-rule FIFOs.

Both alarms are tested at every tick. They are separate from the
scheduled measurements that demonstrate how the gates work.

## What controls the alarm

The eastern packet starts at site 2550. Its 30 bits, low site first,
are the binary expansion of `747322879 + p·2^18 + q·2^20`. Changing p
changes only site 2568. Changing q changes only 2570.

At tick 13, the ordinary cell at **site 2562** holds p AND q. At tick
5525 site 7 holds its complement, the first NAND. At tick 76027 the
alarm fires exactly when the generated AND bit was high.

The [gate proof](../../../Rule30/BobbinRelayGate.lean) checks all
four input settings. It also considers all eight combinations of
inputs and a forced value at the generated head. The
[intervention proof](../../../Rule30/BobbinRelayStock.lean) changes
that one site at tick 13 on a separate copy. Setting the head high
forces the first report, and setting it low suppresses the first
report. The original trajectory has no edits.

## Two ways to supply arbitrary data

* **Serial program.** The ordinary
  [four-slot return](../../hidden_tile/holly_four_station/README.md)
  makes two N turns, then three turns per letter. A zero specifies
  NNN and a one specifies CNN. The final packet is released onto
  [period-101 stock](../../hidden_tile/holly_serial/README.md).
  Both periodic exteriors are explicit. The eastern one is blank.
  All gates continue to appear in order even after a positive result.
  Compiling the western control region uses inverse propagation.
  Its individual cells can depend on several command bits.
* **Isolated strips.** [Shift each template](../../../Rule30/BobbinRelayField.lean)
  to the contact phase, then cut it into intervals. Data letter i
  alone chooses the sites from `cut(i+2)+1` through `cut(i+1)`,
  where `cut(k) = 2225 − 208611k`. A fixed periodic western tail
  works for all words. The [trigger theorem](../../../Rule30/BobbinRelayTrigger.lean)
  covers both reports through the first positive, or all time
  for negative runs. The controller keeps cycling on a negative run.
  This version makes no claim about the suffix after those reports.

In both cases the first possible positive at letter i, counting from
zero, reports at **284638 + 208611i** and again 69537 ticks later.
A positive conjunction reports earlier at ticks 76027 and 145564.
Adding further letters does not defer the first report.

## Following every generated NAND in the serial program

Write T = 69537, B(j) = 5525 + Tj, L = length(w) and let r start at
p AND q. These are the exact coordinates in the
[Lean schedule](../../../Rule30/BobbinRelayTrace.lean).

| Stage | Tick | Site | Value |
| --- | ---: | ---: | --- |
| Initial NAND | B(0) | 7 | NOT (p AND q) |
| Complement of letter i | B(3i+2)+64233 | 2446 | NOT w[i] |
| Updated OR | B(3i+3)+2 | 6 | r OR w[i] |
| Updated complement | B(3i+4) | 7 | NOT (r OR w[i]) |
| Last NAND | B(3L+1)+1 | 3 | Final r |

After each triple, r becomes r OR w[i]. At the middle sample of
each triple, the arriving register has three possibilities. State
3 is still negative, state 2 is newly positive and state 4 was
already positive. [Two ordinary ticks](../../../Rule30/BobbinRelayRead.lean)
put 0, 1 and 1 respectively at the same physical site 6. No external
OR of two sensor readings is needed.

For every input, these 2 + 3L raw samples match all the NAND outputs
of the [original five-rule source](../../../Rule30/BobbinStationFoldSource.lean).
Each corresponds to an actual high at a strictly increasing source
command index. The high appends `00100` for zero or `0` for one.

The [all-tick proof](../../../Rule30/BobbinRelayFold.lean) also gives
the precise report set. Once a positive appears, each remaining
launch reports through the final launch at tick 145564 + 208611L.
The [last launch theorem](../../../Rule30/BobbinRelayFinite.lean)
excludes any later reports. The spatial pattern covers −18929
through −483. The vertical one covers 18080 successive ticks at
site −850. All report dates refer to the start of a match.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research.bobbin.relay.bobbin_relay_fold 110 --scan --source
python3 -m research.bobbin.relay.bobbin_relay_fold 11 --flip --scan
python3 -m research.bobbin.relay.bobbin_relay_fold 01 --full --scan
python3 -m research.bobbin.relay.bobbin_relay_fold 1001 --strips --scan
python3 -m unittest tests.python.bobbin.test_bobbin_relay_fold
lake build Rule30.BobbinRelayTrace
```

The first two characters are p and q. In `110` the conjunction
succeeds immediately and the remaining letter is zero. The physical
NAND sequence is `01101`. The five alarms begin at ticks 76027,
145564, 215101, 284638 and 354175. The separate compressed source
run empties at command 2608331594477331664597365.

The [native replay](bobbin_relay_fold.py) defaults to the exact
finite cone for the requested measurements. `--full` builds the
entire finite serial patch and verifies one additional western
period. `--scan` checks every vertical window through the covered
reports. `--flip` changes only the generated AND site in the
diagnostic. The optional FIFO replay is expensive for long inputs.

This family still computes a regular predicate. It accounts for all
NAND highs of these programs, while omitting other FIFO commands.
The four-slot register does not autonomously generate a growing
supply of future commands. That missing step still matters for
universality.
