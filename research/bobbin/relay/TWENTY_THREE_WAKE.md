# A generated contact controls unbounded pulse growth

[Program model](TWENTY_THREE_PROGRAM.md) · [Meter](TWENTY_THREE_METER.md) · [Countdown](TWENTY_THREE_SATURATE.md)

A legal finite arithmetic program computes a pulse count `i`.
One raw Rule 30 site then carries either the zero or the positive
test of that count. It starts a second arithmetic stage on the same
orbit. At every subsequent epoch `j` the new count equals `j` if
that site was high and zero if it was low. The initial row has a
finite patch, a fixed 152-ray western period and blank east.

The program and the choice of zero or positive test go in the
initializer. Neither the first count, its test result, the second
count nor a limit on epochs is needed. No external operation
restarts the evolution or copies the value between stages.

## An example with one input bit

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_wake 00+ Z 10+ --carry 1 --trial
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_wake.py'
```

In this example the initial carry at site −9 is the only input bit.
The first digit adds it to the count. `Z` consumes that count and
sets the carry on zero. The last digit adds the complementary sum
to the now empty count. With the positive selector the resulting
Rule 30 contact is the initial bit.

| Initial carry | Site −811 at tick 1677 | Counts after successive gain words | Raw reports |
| --- | --- | --- | --- |
| 0 | 0 | 0, 0, 0, 0, … | 1111… |
| 1 | 1 | 1, 2, 3, 4, … | 0000… |

Report `j`, starting with zero, samples site `−1181 − 56j` at
tick `2421 + 96j`. The zero selector exchanges these two rows.
The extra `--trial` lines describe separate diagnostic runs in which
only the computed contact at tick 1677 was flipped. This exchanges
every subsequent report and growth rate for either input.

## How the receiver works

Ray `r` at tick `t` is ordinary site `t − r`. One 12-tick pulse
is the chronological trit word `200212201220`. The arithmetic
interface carries `i` pulses followed by a register marker. A hold
digit `11.` first forces a high marker without changing the count.
The ordinary 90-ray receiver is the word `BAAAAA`, where A is 14
rays of `0x3e28` and B is 20 rays of `0xf8ba8`, low bit first.
It survives each passing pulse. If the entry ray is n, then on
visits `r = 0,…,i` its bit at tick `12r + 9` is high exactly for
`r = i`. On each earlier visit, the same head and receiver return
twelve ticks later with one fewer remaining pulse.

The positive-test option applies the fixed mask `0x1afa51343` to
the first 34 rays of the receiver at its entry time. The inverse
compiler prepares this state before the ordinary run starts. At
tick nine the two entire orbits differ at exactly the one pin on
ray n. For either input count the program options give opposite
pin values. Both paths have exactly the same unread suffix by tick
60. Here is the complete exit table for a pin value b.

| Pin b | Count at ray n + 90 | Register at ray n + 90 |
| --- | --- | --- |
| 1 | 0 | 0 |
| 0 | i | [i = 0] |

The receiver alone preserves `i` and clears the register in the
ordinary zero-test mode. The masked mode clears `i` and writes
the zero test. A separate one-cell intervention can launch the
high path early at **any** positive visit. The unedited countdown
produces that launch on the last visit.

The digit `00+` next adds the register to the count. A low pin
now leaves a strictly positive count, including for `i = 0`. A
high pin gives zero. The `P` instruction clears this count and
places the opposite of the pin in the carry. All subsequent
152-ray words are identical, `0100100000` with 0 for A and 1
for B. They preserve the carry. A high carry takes eight pulses
and a low carry takes nine. Against a reference cost of eight
pulses this adds exactly b each time.

## Physical schedule and limits

Let T and n be the receiver entry time and ray, after the program,
its alignment padding and the final hold. The pin is at tick
`T + 9` on ray n. At tick `T + 648 + 96j` the running count is
`j b` on ray `n + 962 + 152j`. For each positive j the raw cell
on that ray nine ticks later is `1 − b`. It can be read directly.
The replay separately scans later ticks in increments of twelve
to recover the delay itself. That scan is an external decoder.

The program length and position fix the sampling line. The report
moves 56 sites west every 96 ticks. This result gives no stationary
all-time alarm, consecutive independent writes to two retained
counters, or universal program. The amplified bit remains constant
after the finite prefix, and the old count is consumed.

## Proof map

All modules start with
`Rule30.BobbinRelayRailTwentyThreeParallelFieldWake`. The main
namespace ends in `TwentyThree.ArrayBit.Parallel.Field.Wake`.

| Suffix | Checked statements |
| --- | --- |
| `Pin`, `Plate`, bare module | `switch`, `visit`, `diagnostic` prove the exit table and the earlier-launch trials. |
| `Mask`, `Mode` | `concentrate`, `use`, `profile` compare the two untouched orbits. |
| `Gain`, `Waves`, `Period` | `advance`, `stable`, `restore` verify the infinite gain word and phase recovery. |
| `Launch` | `activate`, `trigger`, `report` connect the live pin to every gain epoch. |
| `Pipeline`, `Signal` | `Pipeline.pair`, `grow`, `signal`, `scan`, `changed` cover every finite legal prefix and the diagnostic. |
| `Exterior`, `Align` | `Pipeline.exterior`, `fixed`, `run` give a common absolute phase using at most eighteen neutral holds. |
| `Bit` | `Pipeline.one`, `first`, `pulse`, `invert` certify the explicit one-bit example. |
