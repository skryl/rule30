# Two literal pins select a recurring data bit

A query bit and a storage bit occupy one cell each, five sites apart.
At the first slot with a high query, Rule 30 turns the stored bit into
a 34-tick timing difference. One fixed 17-cell station reports the
selected bit. Every query-free row stays silent there forever.

At tick zero slot k has its storage cell at 1101 + 702k and its
query cell at 1106 + 702k. Both can be set independently with no
other changes. The finite row compiler uses the same 40,596-cell
western period and the same 702-cell eastern period at every size.

## What to watch

Read the 17 cells starting at site −198, left to right, each tick
starting at zero. The first occurrence of either word gives the
answer without any timing input.

| Stored bit | First word | First cell |
| ---: | --- | ---: |
| 0 | 10001100010001100 | 1 |
| 1 | 01000000100101100 | 0 |

If k is the first high query, both answers occur on the same
schedule. The first report is at tick 4059 + 2388k. Its cell 34 ticks
earlier at site −216 holds the stored bit directly. Each successive
copy appears 1776 ticks later and 612 cells farther west. Each
corresponding word is again the first report at that station.

For queries 00101 and data 01100 the first high query is at index
2. Site −216 becomes 1 at tick 8801. The first word at −198
arrives at 8835. Later high queries do not affect this answer.

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_phase_delay_latch 00101 01100
python -m research.general.grid_revisit.grid_revisit_phase_delay_latch 00101 01100 --count 6 --flip 2
python -m unittest tests/python/general/test_grid_revisit_phase_delay_latch.py
```

The replay scans both words at −198, then samples the raw cells
and corresponding words. Its silence check ends at the last
possible answer for that input length. Lean's silence result covers
all future ticks, including infinite query-free tapes.

## How the clock lines up

An active slot issues the outgoing period-17 pulse after 287 ticks for
zero and 321 ticks for one. Every earlier inactive slot takes exactly
612 ticks to relay either pulse, independently of its own data.
A 764-cell converter takes another 591 ticks and produces a
period-34 low state at time 878 + 612k + 34d for selected bit d.

The western field holds ordinary true commands. Each pair spans
2388 rays and takes 1776 ticks, moving 612 sites west in physical
coordinates. Each additional inactive slot thus places the answer
one pair later on the same stationary detector. In the last plate
the two possible exposures take 522 and 488 ticks respectively.
The 34-tick difference cancels the stored delay. The two resulting
17-cell words are absent from the entire idle field and the approach
to the station.

## Proof and limits

In the Lean namespace `Rule30.Grid.Revisit.PhaseCounter.Delay.Latch`,
`select` and `read` certify the pins and timing. `copy` proves every
raw copy. `Signal.first` characterizes the first word at −198 in
both directions. `Signal.station` covers all later stations.
`Signal.alarm` proves that **either** word occurs at any time exactly
when some query is high. The bit itself has a first-hit guarantee.
Later marks at an already visited station remain unrestricted.

`Gate.force` proves a causal diagnostic in both directions. Setting
just one generated raw cell on any visit forces all later raw copies
to that value. The intervention can disturb the word on that same
visit. Ordinary runs use no edits.

## The same cell in a two-bit register

For a [Wheel program](WHEEL.md) of length m, the first visit is at
tick 2647m + 488 and site −935m − 171. The cell contains the OR
of the two retained bits. It keeps giving the OR every 1776 ticks
and 612 sites west. The full register remains available separately.

| Register before | Generated cell | Force zero | Force one |
| --- | ---: | --- | --- |
| 00 | 0 | 00 | 10 |
| 01 | 1 | 00 | 01 |
| 10 | 1 | 00 | 10 |
| 11 | 1 | 00 | 11 |

`Gate.Live.read` and `Gate.Live.force` cover every visit after every
finite program. The OR is an ordinary physical output. The last two
columns show what happens in separate one-cell intervention runs.
Setting 00 to 10 produces the correct high cell at the next visit.
It takes one further visit for the standard two-bit pulse to return.
The proof checks that transient over all eastern continuations.

```sh
python -m unittest tests/python/general/test_grid_revisit_phase_delay_latch_gate.py
```

The requests are supplied at initialization. Turning a generated
answer into a fresh request or a rewrite of an unvisited slot is
still open. See also [prefix parity routing](RANK.md).

## Selecting an address 3060 ticks apart

The alternative `Latch.Select` layout lets the selected storage bit
change the incoming delay by a larger unit. Each record has two
coincidence slots nine period-17 slots apart. Its request mask
enables both. The first also requires the literal storage bit and
the second has that operand fixed high. Zero therefore takes the
later path. The complete record spans 7020 cells. Each request
occupies a mask and each stored bit still occupies exactly one cell,
at 945 + 7020k relative to the converter.

`Select.active` proves that the phase-24 converter receives its
low state at 742 + 3060(2k + 1 − d) ticks for first request k.
`Select.edit` proves that changing d modifies exactly that one cell.
`Select.absent` gives an unbroken clock forever with no request.
`Select.east` and `Select.periodic` cover the common 7020-cell
eastern tail for finite data. The western continuation is free for
another controller. The test follows the moving boundary to check
the arrival directly.

```sh
python -m unittest tests/python/general/test_grid_revisit_phase_delay_latch_select.py
```
