# Finite stationary trit programs with permanent shutdown

Supply a finite list of n [maps on three states](../three_sync/README.md)
and one starting trit. No infinite list of instructions is needed. A
single finite patch between a **fixed period-101 west and blank east**
gives the following result for any requested trit z and any tick t.

```text
bell(z) fires at t  iff  t = 3232 j, 0 ≤ j ≤ n and the state after j maps is z.
```

After the last report the detector stays silent forever, even on the
empty program. The same row works for all three detectors. Their
positions and widths are unchanged. The patch runs from
−76 − 4141(8n+1) through site 21. The bound is 4239 + 33128n sites.
Every site below −2 is independent of the starting state.

## Ending the stream

The final two keys are 0 and 1. Supply the last key on pure stock
all the way to the west. The [last marker](../../../Rule30/DoubleTapeThreeEnd.lean)
turns east and continues moving away. Before tick 304 of this last
turn the ordinary phase checks exclude key 0. From tick 304 onward,
sites −34 through −28 show a translate of the stock. None of its
101 phases matches key 0 there. This excludes all further reports.

[Finish.continued](../../../Rule30/DoubleTapeThreeEndRun.lean) accepts any incoming
physical trit with the prescribed lower tape. Through the tick before
the last key, there is enough shared tape to compare to a run with
an infinite instruction supply. The final key and all later ticks use
the departing marker proof. `Finish.sample` identifies the actual
returned trit at every instruction boundary.

## Bounding the input

The triangular inverse could in principle change cells arbitrarily far
west. [Finish.rewind](../../../Rule30/DoubleTapeThreeEndPeak.lean) gives a uniform
bound. An image triple 010 forces the predecessor's first bit to one.
That one also fixes the OR used by its western neighbor. Every earlier
predecessor bit is then fixed by the image and the two bits to its east.

For a cut at the chosen phase of the stock, moving backward through a
turn costs 6, 4, 3, 12 and 21 cells in successive ticks before the phase
repeats. Thus 404 ticks lose at most 80 × 46 + 25 = 3705 sites. Include
the 404 sites occupied by the command and round up to a multiple of
101 to get 4141. [Finish.physical](../../../Rule30/DoubleTapeThreeEndStock.lean)
uses this bound to give an ordinary `Encoding`. The program, initial
state and number of maps can all depend on the input.

The [counter application](../three_schedule/README.md) proves one
family of unbounded-time halting equivalences with these finite rows.

```sh
lake build Rule30.DoubleTapeThreeEndStock
python -m unittest tests.python.double_tape.test_double_tape_three_end
python -m research double_tape_three_end 0 120 210 202
```

The example reports state 0 at ticks 0 and 9696, state 1 at 3232
and 6464, and state 2 never. Tests also compare all lower sites of a
final turn well into the original periodic exterior.
