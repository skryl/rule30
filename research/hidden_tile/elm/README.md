# An oscillator broken by a generated launch

Observe site **0**. For the complete duration of an [Oak](../oak/README.md)
program this bit follows the same period-101 clock, including during
earlier generated launches. On a miss in the last job, it continues
that clock forever. An occupied final launch breaks the clock.

Two fixed tests run independently on every tick.

* Compare the bit at site 0 with the bit there 101 ticks earlier.
* Look for the five simultaneous bits **00100** at sites 0 through 4.

The tests give the same eventual answer. The second needs just
one snapshot. Neither has to count jobs or wait for a designated
start signal. The first match of the five-bit pattern comes
22 ticks before the first clock discrepancy.

Import `Rule30.HiddenTileElmTiming`. Names below belong to
`Rule30.HiddenTile.Elm`. Theorems [result](../../../Rule30/HiddenTileElmSignal.lean)
and [first](../../../Rule30/HiddenTileElmTiming.lean) connect both tests and
the exact first times to the actual occupied raw contact.

## A card program

Each card contains two bits. The selector chooses which bit to send
to a fresh singleton Queue job with cyclic program (1, ε). A selected
one writes a one and reads it at the marked phase. On zero the queue
empties. The returned result becomes the selector for the next card.
There are n+1 cards, with no upper bound on n.

The whole finite patch starts at site zero. Both infinite exteriors
are fixed, using the western 101-cell word from Oak and eastern
zeros. The patch length is at most **100227 + 1071028 n**.
Its final two bits are the initial selector and a one.
Changing the selector in an ordinary installation changes exactly
that one cell. See [literal](../../../Rule30/HiddenTileElmBoard.lean).

Write C for the selector position and p = 153004 i for the start
of card i, numbering from zero. All coordinates are physical.

| Tick | Site | Activity |
| ---: | ---: | --- |
| p | C | Current selector |
| p + 7 | C − 7 | Selected writer |
| p + 8642 | C − 7958 | Raw Queue writer |
| p + 8648 | C − 7960 | Start of the empty launch band on a miss |
| p + 8740 | C − 7865 | Generated head on a write |
| p + 12965 | C − 8695 | Result |
| p + 153004 | C | Restored selector if another card follows |

The writer and generated head of any occupied job can be separately
vetoed. In each diagnostic replay, flip a single physical bit at
that contact and allow ordinary evolution from there. Theorem
`modified` gives the same two tests for the changed sequence of
raw jobs. Ordinary installations make no edits.

## Two finite encoders

[Delay](../../../Rule30/HiddenTileElmParity.lean) uses selector zero, n copies
of 01 and a final 10. The first n jobs all miss. The last writes and
reads its generated one. Vetoing either occupied contact keeps the
clock running forever. See `coldStart` and `waits`.

The [parity encoder](../../../Rule30/HiddenTileElmParity.lean) uses an arbitrary
word. Each symbol supplies the card 10, then 10 on a zero or 01 on
a one. Append a final 10. For initial selector one, **the clock
breaks exactly for an odd count of ones**. Toggling either contact
at any earlier occupied job reverses the verdict, including from
permanent silence to detection. See `odd`, `choice` and `reverse`.

This is an all-time detector of the **last** generated launch. Earlier
jobs can supply essential intermediate results while the clock runs
undisturbed. The stored control between jobs is one bit. Every job
begins a new singleton queue. The encoder prepares the card sequence,
including which card is last, by a backward pass independent of the
initial selector. It does not carry an arbitrary growing tape across
cards.

## Opposite directions on the same stock

Let T = 153004 n + 12965. At T the common 18 cells preceding
C − 8695 contain 24507, least significant bit first. Starting
at C − 8695 the two [payloads](../../../Rule30/HiddenTileElmPick.lean)
are 2 on four cells for a miss and 0xba07 on sixteen cells for
an occupied head. All higher sites are unrestricted.

After 54 ticks the miss produces a Compass signal moving one site
east every ten ticks. The oscillator stays on the western stock.
After 55 ticks an occupied head produces the opposite signal,
moving six sites west every 41 ticks.

The exact placement and dates use
[these integers](../../../Rule30/HiddenTileElmSite.lean), with remainders
in the range 0 through 100.

```text
m = floor((7T+80)/6)
k = m + ((17(−8630−10T) − m) mod 101)
C = 8720 + 6k
D = T + 55 + 41k
```

Site j in the undisturbed five-cell window reads bit
(10t+j) mod 101 of 863665196630573900275863889223, counting
the low bit as zero. The phase is independent of the cards,
their number and the selector. No undisturbed phase contains
00100. [Slab](../../../Rule30/HiddenTileElmSlab.lean) and
[Cross](../../../Rule30/HiddenTileElmCross.lean) bound the first visible
departures even between complete steps of the westward signal.

* The first 00100 is at **D − 40**.
* Site 0 first differs from its value 101 ticks earlier at **D − 18**.
* At D the five-bit word occurs again and the clock bit differs
  from the undisturbed phase.

## Replay

```sh
make hidden_tile_pin preload_fast orbit_fast
python3 -m research hidden_tile_elm --delay 0
python3 -m research hidden_tile_elm --delay 0 --veto 0 child
python3 -m research hidden_tile_elm --delay 1 --through 166100
python3 -m research hidden_tile_elm --word 1 --selector 1 --through 320000
python3 -m unittest discover -s tests -p test_hidden_tile_elm.py
```

The first example samples the entire stationary trace from 0 through
634785. It finds 00100 at 634745 and the first break at 634767.
With the child veto there is no match in that interval. The Lean
theorem covers the infinite remainder. A full replay grows rapidly
with the number of cards. The optional `--through` bound shortens
only the sampled stationary trace. All raw writers, launches, card
selections and the marker release are still checked from the
actual installed row.
