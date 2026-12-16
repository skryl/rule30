# Three successive decisions at the same two physical sites

On [Ripple](DOUBLE_RELAY_BOBBIN_TRACK_HEDDLE_RIPPLE.md)'s waiting guard,
three pairs of independent initial digits can each launch a permanent
report, suppress the rest of the commands, or proceed to the next pair.
The same two sites carry the controls at all three decisions. The only
public detector is the word `1011` at site 2, tested at every tick.

Use [Heddle](DOUBLE_RELAY_BOBBIN_TRACK_HEDDLE.md)'s period-143 west.
Through site 2807, sites 0 and up are the little-endian integer
`0x219f70997a` with an additional one at site 300 and the following six
independently written bits. The entire suffix from 2808 is free.

| Pair | Initial sites in order | Turn n | First possible hit from this pair |
|---:|---:|---:|---:|
| 0 | 344, 429 | 123 | 1386 |
| 1 | 470, 565 | 189 | 2112 |
| 2 | 710, 744 | 229 | 2552 |

A pair is live if every earlier pair was `01`. Set T = 11n.

| Live pair | Site 31 at T−3 | Site 22 at T−2 | Site 17 at T+2 and T+8 | Effect |
|:---:|:---:|:---:|:---:|---|
| 00 | 1 | 0 | 11 | Report from T+33 |
| 01 | 1 | 1 | 10 | Continue |
| 10 | 0 | 1 | 10 | Suppress all later reports |
| 11 | 1 | 0 | 11 | Report from T+33 |

A positive report recurs every eleven ticks with no early or intervening
hits. Exhaustion after three `01` pairs and all suppressions enter the
closed low field by turn 252. Across the 64 seeds the first-hit counts
are 32, 8 and 2 respectively. The other 22 remain silent.

## A causal test on the advancing branch

At a live `01`, lowering the generated first control alone suppresses the
whole remaining computation. The closed low field is reached within 13
additional turns. Lowering the second alone starts this pair's report
instead. Lowering both also starts this report. The second site lies
outside the first one's next-tick influence, so no compensation is needed
to keep its value. The unedited pair continues reading the later inputs.

For example, `01 01 00` first reports at 2552. At the first live pair, a
single change at site 31 on tick 1350 gives permanent silence. Changing
site 22 on tick 1351 alone instead gives the first hit at 1386. The same
two tests at the second pair give silence or first hit 2112. The
overlapping detector windows across each diagnostic edit are included.
No writes or appointments are needed to run the original board.

The six input positions and their timings are fixed. This establishes a
three-command physical branch with arbitrary later digits. It leaves open
the extension to an unbounded command stream and reuse after a report.

## Formal and executable checks

All names are in `Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork`.

- `Program` proves `sites` and `shared`, certifying all six inputs are independent.
- `Phase` proves monotonicity of the returning register on the waiting
  guard. `Inputs` gives finite-cone propagation for both actual and
  substituted physical bits.
- `Table` verifies the packed conditions for all 64 inputs. `Signal`
  proves `controls`, `signal`, `transfer`, `silent`, `chosen`, `alarm`
  and `behavior` on the unedited trajectory.
- `Film` proves `history` for a comparison retaining the earlier rows.
  `Command` proves `interventions`, `stop`, `send`, `untouched` and
  `steerable` for all four control settings on an advancing command.

```sh
lake build Rule30.DoubleRelayBobbinTrackHeddleForkCommand
python3 double_relay_bobbin_track_heddle_fork.py --all
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_heddle_fork.py'
```
