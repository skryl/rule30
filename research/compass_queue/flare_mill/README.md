# Mill · a conditional word between two stationary readers

A cyclic tag program can append `10` or append nothing. A single
moving Rule 30 bit represents the presence of that two-symbol word.
Two stationary columns signal the first append and the later use of
its generated 1. A third column, always **site 2**, completes its first
`00` exactly at the first empty command. Each column can be watched on
every tick from startup. The productive control never reports.

The time between the two reads grows with queue length. For **one fixed
quiet row** a separate intervention can also initiate the process after
arbitrarily many complete rewrites. No distance changes in this test.
Every candidate date at a given width has its own literal input cell.

## An example

The appendants are `(000, 0, 0111, ε, 10)`. Start at phase zero.
The unmarked input is `01110011100111`. Change its tenth symbol from
0 to 1 to obtain `01110011110111`. The Rule 30 rows differ only at
site 3167. This is the case `n=1, i=1`.

| Command count | Tick | Measurement |
|---:|---:|---|
| 5 | 572 | The high operand arrives at site 2881 |
| 9 | 611 | First 00 at site 2862. The phase-four 1 selects the append 10 |
| 10 | 1144 | The pending pair is at the end of the queue. Site 2595 reads 1 |
| 15 | 1716 | Site 2309 reads 1 as the pair advances |
| 20 | 2288 | Site 2023 reads 1. The next five-symbol prefix is 01111 |
| 24 | 2327 | First 00 at site 2004. The 1 of that same 10 now selects another append |
| 58 | 6316 | First 000 at site 10. The sole remaining source bit is a generated 0 |
| 59 | 6331 | First 00 at site 2. The source queue has emptied |

Counts refer to states after that many commands. In a state with a
nonempty queue the next deletion and appendant are determined by the
current head. The column times above date the **selection** of the
appendant. The last line dates the actual empty state.

One can instead run the quiet row until tick 1716 and change site
3167 there. All the displayed times increase by 1716. The source has
already replaced the entire initial queue. In this delayed experiment
either of the following additional changes, applied separately, keeps
the site-2 clock quiet forever.

* Remove the presence bit at tick 4004, site 2023.
* Change the last bit of the first `000` at tick 4028, site 2012.

The second experiment can still give a later `000` at site 2012
(tick 4050). The permanent guarantee concerns the downstream clocks.

## The complete family

Let `V=00111`. The continuing queue is `0111 V^(n+1)`.
Each of the `n+1` alternatives changes one block, at zero-based
index `i`, to `10111`. The resulting input length is `5n+9` in
all cases. The continuing queue rotates back to itself after five
commands. On a changed input define `K=3n+7+i`. Every phase-three
head is high before count `5K+3`, when the queue is exactly `0`.
It empties one command later.

The changed block selects `10` at count `5i+4`. At count
`5(i+1+j)` for every `0 ≤ j ≤ n+1` the entire source queue is

```
0111 V^(n+1−j) 10 V^j
```

Dropping just the displayed pair restores the continuing queue.
In the accumulated writes, dropping the first `5(i+1)` symbols
gives exactly `10 V^j`. This identifies the later read with the original
append. After the pair arrives, further source passes rewrite the
remaining blocks, eventually leaving five zeros and then the singleton.

### Installing a row

Set `a=3n+7`. Use the period-143 Flare word `bit(38+x)` through
site `123+286(a+n)−1`. At each site `21+286(a+i)`, copy the original
bit at index `4+5i` for `0 ≤ i ≤ n`. Next put `176` low bit first
in eight sites and use zeros forever to the east. With the western
period indexed from site `9+286a`, this patch is `122+286n` cells long.
The encoder copies all operands. It never locates the exceptional one.

For a standalone positive sender at `X=21+286K`, it suffices to have
the unchanged period with a 1 at X for all sites below `X+20`.
The east continuation is arbitrary. This is `Cut.Wide` at `X−12`
with both arguments true. The shield on the continuing installation
preserves the full range of eligible launch sites at every multiple
of 572 ticks. These are the hypotheses of `ready`, `movingBit` and
`Station.columns`.

### Reading a run

One rotation takes 572 ticks. Command offsets within it are
`0, 8, 16, 24, 39`. For each `0 ≤ p ≤ K` the following events occur.

| Fixed site | Event | First tick or sampling identity |
|---|---|---|
| `21+286p` | First high among rotation starts | `572(K−p)` |
| `10+286p` | First 000 on ordinary ticks | `572(K−p)+24` |
| `2+286p` | First 00 on ordinary ticks | `572(K−p)+39` |

In particular take `p=a` for selection, `p=a−n−2` for rereading,
and `p=0` for exhaustion. At the first two readers, sample the
four cells at offsets `−10..−7` from the presence site and that
site itself. These are the literal five-symbol prefixes before and at
the relevant reads, in the ranges proved by `passInput` and `supply`.
The detectors need none of those scheduled measurements.

## What the tests establish

The same traveling bit that selected the append continues as a flag
for the optional word. The pending segment has `n+2` physical positions.
Removing its flag at **any** one of them, or vetoing the corresponding
first `000`, keeps all clocks at that and every lower station in the
original eleven-tick rhythm. The source comparison removes the entire
optional word. Flipping the content of its first symbol while retaining
its length would be a different experiment.

This is one distinguished word among identical circulating blocks.
The source proof tracks every symbol. The physical proof tracks the
prefixes, pending-word indication, and clocks. It does not store two
independent pending words, restore an arbitrary source configuration
after a veto, or establish closure for multiple changed operands.
The natural inputs begin with the marked bit already present. The
arbitrarily late changes are controlled comparisons on copies of the
quiet trajectory. A sender controlled by general runtime queue data
is still needed.

## Checks

```sh
lake build Rule30.CompassQueueFlareMillVeto
python -m unittest discover -s tests -p test_compass_queue_flare_mill.py
python -m research compass_queue_flare_mill 1
python -m research compass_queue_flare_mill 1 1
python -m research compass_queue_flare_mill 1 1 --wait 3
python -m research compass_queue_flare_mill 1 1 --wait 3 --cancel 2
python -m research compass_queue_flare_mill 1 1 --wait 3 --cancel 2 --at-pin
```

Lean namespace `Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill`.

| Module suffix | Main results |
|---|---|
| `Source` and base | `finalPass`, `generated`, `returns`, `refreshed` |
| `Packet` | `produced`, `packet`, `erase`, `arrival` |
| `Code` and `Motion` | `extent`, `one`, `ready`, `movingBit`, `passInput`, `supply`, `reread` |
| `Columns` and `Time` | `Station.columns`, `heads`, `byStep`, `timed`, `correct`, `threeDates` |
| `Delay` | `stations`, `witness`, `unbounded` |
| `Veto` | `only`, `veto`, `quietAfter`, `causal` |
