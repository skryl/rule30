# A single generated Apex message bit controls the next return

Take the ordinary [Apex return](../overview/README.md) with no extra spins.
At tick **16432**, site **109** is the first cell of its 38-cell message.
Compare two runs from the same input. Leave one alone and complement
that cell once in the other. Run both for 260 more ticks. Both land
at the original origin at tick **16692**, with the same entire western
continuation. These are the resulting phase labels.

| Input | Ordinary | Edited | Input | Ordinary | Edited |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 5 | 8 | 7 | 13 |
| 1 | 1 | 0 | 9 | 12 | 8 |
| 2 | 10 | 0 | 10 | 9 | 8 |
| 3 | 6 | 0 | 11 | 5 | 1 |
| 4 | 13 | 5 | 12 | 4 | 0 |
| 5 | 11 | 13 | 13 | 14 | 5 |
| 6 | 8 | 11 | 14 | 15 | 0 |
| 7 | 3 | 13 | 15 | 0 | 13 |

Every row in the table has a physical witness at the landing time.
The two readings at sites **9 and 12** differ as a pair between the
two runs. No guard beyond the phase word or the received message is
required. In particular the certification still works if the cells
east of the message are chosen independently for the two landings.

With `k` extra spins, edit at tick `16432 + 70k`, site `109 + 7k`.
After `260 + 16k` more ticks the two labels in the table have each
advanced by `k` modulo 16. The same continuation can launch subsequent
commands on both runs. As a replay example, start at 15 and run turns
with 0, 6 and 0 extra spins, editing only the middle message. The two
paths are 15 → 0 → 8 → 7 and 15 → 0 → 11 → 5.

## Stationary observation

Use `Fixed.lower` as the continuation of an unpadded return. From
the return onward, the column at **−884** on either run is the common
baseline with at most one high added at tick 2115 after the return.
The seven-bit word `0111001` starts at tick 2109 after the return,
ending at absolute tick **18807**, precisely in these cases.

* The ordinary run marks only input 11.
* The edited run marks only inputs 0, 4 and 13.

Thus the one intervention can both suppress and introduce a later
pulse. For all other inputs the entire subsequent column is unchanged.
The all-time guarantee here starts on the return row. It does not check
for matches earlier in the initial turn. The edit is a causal test.
The ordinary turn uses no external input during flight.

## Verification

`Rule30.TagRelayApexFlipCheck` checks sixteen six-bit suffix certificates
with the original landing patch and original western edge history.
`Rule30.TagRelayApexFlip` proves `Flip.fixed_single`, `Flip.returned`,
`Flip.visible`, `Flip.alarm_pair` and `Flip.sensor_changed` in
`Rule30.TagRelay.Apex`. The all-time result uses the full western
continuation. The finite replay checks 3,967 western sites and samples
the column through tick 2317 after the last return. That entire light
cone lies inside the guaranteed continuation on the west.

```sh
lake build Rule30.TagRelayApexFlip
python3 -m research tag_relay_apex_flip
python3 -m research tag_relay_apex_flip --full
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_flip.py' -v
```
