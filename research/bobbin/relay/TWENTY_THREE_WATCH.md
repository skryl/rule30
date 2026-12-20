# Nine cells reveal a broken clock

One Rule 30 row stores a sequence of independent bits. Every 23 ticks
all bits flip, while each tile continues to send the same clock to its
neighbor. Nine cells inside any tile tell us its bit and clock phase
at every tick. They also identify the first departure from the clock
without knowing the initial data or how long the clock has run.

The detector is a fixed local predicate on a window moving one site
right per tick. It does not by itself turn a clock break into a
conditional instruction. The timing of a break on the rows below
depends on the installed background and data. A connection to program
termination remains open.

## Replay

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_watch 010 --cycles 5 --search
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three*.py'
```

The replay uses the accelerated forward runner when available.
The search checks every contiguous window of each candidate width.
Nine cells is the shortest width for the particular test requiring
all 46 phases to be distinguishable after removing the two eastern
cells. It makes no claim about the minimum width of other tests.

## Array

[Array](../../../Rule30/BobbinRelayRailTwentyThreeArray.lean)
defines a 299-cell clock word and two different 372-cell memory
tiles. Each piece receives and emits the following chronological
23-trit sequence, using the [two-cell trit convention](TWENTY_THREE.md).

```text
20212121212121212121200
```

After the 23 ticks the clock word is unchanged and each memory tile
has become the other. These exact transitions give a row-wide
[clock invariant](../../../Rule30/BobbinRelayRailTwentyThreeArrayRun.lean).
[ArrayBoard](../../../Rule30/BobbinRelayRailTwentyThreeArrayBoard.lean)
places the repeating clock on sites zero and above. Tile i occupies
sites −372i−372 through −372i−1. The first data character is on tile
zero. For a finite string, every tile beyond it starts with bit zero.

At every tick t = 23j, site t−372i−5 holds the initial bit of tile i
XOR the parity of j. A change to one whole tile at a 23-tick boundary
changes the corresponding bit at all subsequent boundaries and leaves
the other tiles unchanged. This replacement is a diagnostic. All
replays here use unmodified rows.

## A local test on every tick

[Watch](../../../Rule30/BobbinRelayRailTwentyThreeWatch.lean)
observes the nine bits from site t−372i−179 to t−372i−171 at tick t.
Treat them as a binary integer with its low bit on the east. The
46 possible words of an intact clock are the two bits times the
23 positions within a pulse. Their upper seven bits are all distinct.

1. Use the upper seven bits to look up the nominal bit and phase.
2. Look up the expected nine-bit word for that bit and phase.
3. Signal a break if the observed word differs.

An equivalent test for the signal alone is membership outside the
46-word set. No clock counter or previous observation enters the test.
To see why the decoded phase is reliable even at the first break,
observe that a cell in the moving frame depends on itself and the
next two cells east. If the nine cells were correct one tick ago,
the seven western cells are still correct. A first discrepancy can
only affect the eastern pair. [Watch.depart](../../../Rule30/BobbinRelayRailTwentyThreeWatchFirst.lean)
checks this argument for **any row** with an initially matching
window and a subsequent departure. Later signals and labels have no
guarantee.

## An arbitrarily long clock with a guaranteed first break

[Clip](../../../Rule30/BobbinRelayRailTwentyThreeClip.lean)
keeps 46k+3 cells of the eastern clock and sets the rest of the east
to zero. The full array and the clipped array agree at all monitored
cells through at least tick 23k. Each fixed moving ray on the clipped
row has a power-of-two temporal period. [Break](../../../Rule30/BobbinRelayRailTwentyThreeBreak.lean)
uses this to align an observation at tick 2 with a later multiple
of 46. The nominal windows at these two ticks have different keys.
Consequently every tile must eventually depart, with
[Watch.first](../../../Rule30/BobbinRelayRailTwentyThreeWatchClip.lean)
proving the first signal and its decoded phase on that same orbit.

For data `010` and k = 5, the intact array is quiet forever. A forward
replay on the clipped array gives the following first signals.

| Tile | Tick | Nine cells | Nominal bit | Phase within 23 |
| --- | --- | --- | --- | --- |
| 0 | 354 | 011001001 | 1 | 9 |
| 1 | 685 | 010110111 | 0 | 18 |
| 2 | 1006 | 011000000 | 1 | 17 |

## One-cell switch with the same exteriors

Instead of changing the infinite eastern tail, clear a finite interval
beginning at site 46k+3. Restore the original period-299 clock to its
east at the original phase. The same period-372 zero tiles remain to
the west. For each finite data array, chosen tile and minimum waiting
time 23k, there is a pair of such rows differing at exactly one site.

* A high at the site keeps that tile's entire clock trace intact forever.
* A low eventually trips its nine-cell alarm. It cannot trip through tick
  23k. The first report gives the nominal bit and phase, and the report
  recurs infinitely often. No correctness of the decoded bit at arbitrary
  later alarms is assumed.

[Switch.switch, silent, signal and exterior](../../../Rule30/BobbinRelayRailTwentyThreeSwitchWatch.lean)
prove these statements. The switch position can depend on k, tile index
and data. The observation window moves right one site per tick. The
switch is set at initialization. Receiving a stop from an unbounded
running program is a separate problem.

### Why this is a finite construction

1. [A long enough gap](../../../Rule30/BobbinRelayRailTwentyThreeSwitch.lean)
   mimics the clipped array through its first signal by the light cone.
2. The eastern clock returns in the moving frame after 23 ticks.
   Extending the returning region west by one cell at most doubles
   the return period. This gives a finite bound for deciding whether
   a particular gap will *ever* trip the chosen window.
3. [Search the gap lengths](../../../Rule30/BobbinRelayRailTwentyThreeSwitchDecide.lean)
   in increasing order. Length zero is quiet. The first triggering gap and
   the preceding gap differ by exactly one high.
   [The control theorem](../../../Rule30/BobbinRelayRailTwentyThreeSwitchInput.lean)
   gives the two rows and the repeated reports. The period bound is very
   large, so the replay tries the first possible high and reports an
   inconclusive result if the finite scan ends early.

Run the following command from the repository root after building
`orbit_fast`.

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_switch 010 --cycles 5
```

In this example, site 233 already holds zero. Clearing **only site 234**
of the intact board triggers all three windows.

| Tile | First tick | Nine cells | Nominal bit | Phase within 23 |
| --- | --- | --- | --- | --- |
| 0 | 362 | 011000000 | 1 | 17 |
| 1 | 684 | 110001101 | 0 | 17 |
| 2 | 1029 | 110001101 | 0 | 17 |
