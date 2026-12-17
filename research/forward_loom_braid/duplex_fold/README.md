# Two full Rule 110 generations, read from the center outward

[Read both generations](https://rule30.computer/#circuits?demo=growth&mode=fold2&t=957) · [Simulation checklist](https://rule30.computer/#proof?route=simulation)

One Rule 30 orbit supplies **both updates at every integer site**.
Pick an output position j. Sample a single Rule 30 site twice, seven
ticks apart. Invert each bit. This gives the value at j after one
Rule 110 update and after two.

| Logical position | Rule 30 site | First tick | Second tick |
| ---: | ---: | ---: | ---: |
| 0 | −28 | 50 | 57 |
| −1 | −73 | 110 | 117 |
| 1 | −118 | 170 | 177 |
| −2 | −163 | 230 | 237 |
| 2 | −208 | 290 | 297 |

## Encoding and readout

[Duplex](../duplex/README.md) already streams two updates
for any finite interval or a one-sided sequence. To cover both
directions of the line, copy the five **original** bits at positions
j−2 through j+2, in that order. Concatenate such groups for j equal
to 0, −1, 1, −2, 2, and so on. The board uses no precomputed answers.

At group s, starting at zero, the first reading uses the middle three
bits. The second uses all five. Their physical coordinates are site
−45s−28 and ticks 60s+50 and 60s+57. The schedule is independent of
the input. The [Lean proof](../../../Rule30/ForwardLoomBraidDuplexFold.lean)
covers every position, every finite prefix of groups with arbitrary
exteriors, and periodic tails. If the Rule 110 input has periodic
ends, one can use a periodic western Rule 30 tail and a blank east.
The western period may depend on the input.

The two updates are **fixed-depth**. They are read at different
times and the circuit consumes copies of the original data.
It still takes a separate proof to make a running circuit produce
more generations from its own answers for as long as needed.

## Replay

```sh
lake build Rule30.ForwardLoomBraidDuplexFold
make orbit_fast hidden_tile_pin
python3 -m research forward_loom_braid_duplex_fold 1001110100110101
python3 -m research forward_loom_braid_duplex_fold 1011 --wrap
python3 -m unittest discover -s tests -p 'test_forward_loom_braid_duplex*.py'
```

The first run prints the cells of the original interval at each depth.
The input has zeros on both sides. Those cells also update on each
step. The optional wrap example repeats the source word periodically.

```text
Input   1001110100110101
One     1011011101111111
Two     1111110111000001
```
