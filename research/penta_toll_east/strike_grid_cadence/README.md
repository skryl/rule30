# A live Grid receiver and an eight-rule queue on one orbit

**What works.** A literal encoding of the Latch.Fixed universal
machine shares one unedited Rule 30 orbit with a stationary receiver.
Every authenticated queue command can be observed on that orbit.
Two simultaneous cell highs on a phase-zero command identify the
exact terminal configuration. From then on this pair recurs exactly
every forty commands. A separate one-cell read can detect short
queues. The stationary Plate independently reports the first accepted
pickup forever.

[Needle](../strike_grid_needle/README.md) keeps this exact board
and obtains a one-cell recording from any unknown start time. The
path advances zero, one or two cells east each tick. Its fixed
decoder uses unbounded memory and arithmetic.

[One-cell recording](../strike_grid_path/README.md) adds a
finite initial register field on the same periodic backgrounds. A
predetermined path and a fixed algorithm on the recorded bits then
work from any unknown start time. The algorithm requires unbounded
memory and computation.

**What remains open.** No physical transport from those command
observations to the receiver has been proved. Both moving readings
use a clock synchronized to the input and previous raw heads. Arbitrary
late starts on the *same* orbit pass all local queue tests forever,
even on nonhalting inputs. The receiver therefore needs an authenticated
signal. The first-hit detector alone does not solve universal halting.

The Lean entry point is
[CadenceHandoff](../../../Rule30/PentaTollEastStrikeGridFifoCadenceHandoff.lean).
The names below are relative to
`Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence`.

## Exact physical receiver

Let B = 524,288. Each slot begins with an eight-cell packet at
sites 0 through 7. The current packet represents one of four words.

| Current word | Packet byte, site 0 low | Next word | Plate in this slot |
|---|---:|---|---|
| 11 | 50 | 1 | Silent |
| 1 | 26 | 11 on rejection, 0 on acceptance | Silent |
| 0 | 78 | Empty | Silent |
| Empty | 238 | 0 | Match |

The raw bit in slot k comes from site 168 at tick Bk + 69,108.
[CadencePath](../../../Rule30/PentaTollEastStrikeGridFifoCadencePath.lean)
provides the four physical unary gates on this bit. The last eight
operations differ between gates. [Cadence](../../../Rule30/PentaTollEastStrikeGridFifoCadence.lean)
proves the packet transitions and exact Plate matches at **every raw
tick**, for arbitrary eastern input. A high accepted while in state 1
induces a real stored zero and its subsequent removal. After that,
no eastern traffic can restart the active cycle.

The installation in [CadenceActive](../../../Rule30/PentaTollEastStrikeGridFifoCadenceActive.lean)
has seven western commands, allowing the raw bit exactly on slot
numbers congruent to 5 modulo 7. Only odd slots can change the latch.
Thus the actionable pickups are exactly k congruent to 5 modulo 14.
If k is the first such slot with a high, the first Plate match is
at B(k+2) + 69,537, followed by a match every 1,048,576 ticks.
Without an actionable high the Plate never matches. Its one fixed
word covers sites −118,687 through 7. A listener needs no clock or
initial observer state.

After seven slots the west has returned. The packet has changed
because one endpoint is in an even state and the other is in an odd
state. This remains true after any number of returns, including in
the reporting regime. These two facts establish the hypothesis of
[TrackChime.Cycle](../../../Rule30/TrackChimeCycle.lean) that supplies fresh
moving clock taps indefinitely.

## Installing the moving computation

[CadenceBoard](../../../Rule30/PentaTollEastStrikeGridFifoCadenceBoard.lean)
places the following finite patch at site 8 and fills the remaining
right tail with zeros.

    10 · zero padding · 1 · w · table header · 1

The padding has length (22 − length(w) mod 12) mod 12. For the
universal example w is the actual Latch.Fixed word. The clock period
and tap positions depend on this finite input. The periodic western
background, the eastern blank and the alarm word are fixed. No trace
of the future computation is supplied.

The external reader initializes a date and write extent from the
input. After each actual head measurement it advances both using
the fixed table. At command i, the opening date in moving-period units
is exactly

    D = 2^(3i) · (body(current tape) + 1)
    body(empty) = 0
    body(b followed by u) = 4 + 2b + 8 body(u).

`parsed` proves that the finite moving-band test at this date accepts
**exactly** this command rank and the full pending tape. Band widths
may grow without bound. This result has no externally supplied tape
after initialization. The reader still supplies the schedule and
searches for the clock taps. These operations are distinct from a
stationary finite observation.

## Two ways to see termination on that orbit

### One cell with rounded timing

[Probe.measures](../../../Rule30/PentaTollEastStrikeGridFifoCadenceProbe.lean)
uses rank d = 3i + 3m + 2 to ask whether at most m symbols remain.
Round D down to the nearest multiple of 2^d and add five or six
multiples of 2^d according to the clock's initial tap polarity.
The raw sample at the resulting time is high exactly for length ≤ m.
With m = 8 there are no positives on nonhalting inputs. After halting,
every fortieth command on one residue is positive. This selects the
physical time by integer division of the current date.

### Two simultaneous highs with an additive delay

[Quarter](../../../Rule30/PentaTollEastStrikeGridFifoCadenceQuarter.lean)
and [Marker](../../../Rule30/PentaTollEastStrikeGridFifoCadenceMarker.lean)
avoid that division. When the phase is zero and the head high,
the first eight symbols are forced to be 10000000. A high in that
phase requires at least eight symbols, and the following high must
be at least eight positions away.

The later tap has rank 3i + 26. With half-toggle step U = 2^(3i+25)
its four phases read a, b, !a, !b. Two earlier reference readings
at predetermined offsets from the terminal candidate select a delay
of four through seven such steps. The rotated pattern is 1100.
The unchanged eight-symbol tape lands on the first high. Any
nonempty tail with first bit c adds exactly

    U · (2 + c + 4 body(rest of tail)).

It lands on a low. The rank 3i + 1 head tap is unchanged by every
whole U step. The original head normalization and this calibrated
delay are added to D. The delay depends on the clock and command
rank alone. No present tape, date or extent digit selects it.

[Quarter.terminal](../../../Rule30/PentaTollEastStrikeGridFifoCadencePair.lean)
proves the simultaneous pair is high on a phase-zero command exactly
at the terminal seed. The first cell is also the actual head used
to advance the reader. `Quarter.train` gives the exact forty-command
cadence. `Quarter.raw` specializes to the fixed interpreter. The
two sites move, their separation varies, and the phase test is
part of the external schedule.

## Why the link needs authentication

[PairRoute](../../../Rule30/PentaTollEastStrikeGridFifoCadencePairRoute.lean)
proves both calibration samples precede the pair, and each subsequent
pair lies strictly to the east and later than the preceding one.
For a simultaneous reading at tick T the proposed destination is

    k = 14 · (floor(T / 3,670,016) + 1) + 5.

The pickup at 168 is strictly inside both future cones. These slots
increase strictly. Geometry gives enough time for delivery but does
not force any particular bit at the destination.

[Quarter.Link](../../../Rule30/PentaTollEastStrikeGridFifoCadenceHandoff.lean)
requires that the first accepted pickup be justified by a positive
pair already due, and that some member of each positive forty-train
arrive if the receiver is still waiting. There are no constraints
after the first acceptance. Under this hypothesis `Quarter.fixed`
equates the stationary Plate seen after any cutoff with halting of
the input two-counter machine. [Probe.Link](../../../Rule30/PentaTollEastStrikeGridFifoCadenceLink.lean)
gives the corresponding single-cell statement.

[Replay.unanchored](../../../Rule30/PentaTollEastStrikeGridFifoCadenceReplay.lean)
exhibits the failure of a plausible shortcut. On **every** board,
choose any cutoff and a sufficiently late phase-zero rank. Start the
reader there using the singleton seed's date. Every subsequent
complete-tape parse, actual head read and appendant delay passes.
The resulting simultaneous pairs even have the exact forty-command
pattern forever. On a nonhalting input the authenticated pairs on
this very same orbit stay silent. Thus checking the whole proposed
future cannot on its own replace synchronization to the correct
start. This excludes a particular kind of unanchored dispatch, with
other methods of authenticating the traffic still open.

## Two universal startup tests

[CadencePeriod](../../../Rule30/PentaTollEastStrikeGridFifoCadencePeriod.lean)
is the Lean entry point for the startup analysis. It imports the
receiver and moving-queue results.

Let N = 7^data · 11^x · 13^y, where data is the interpreter's
table numeral. Its initial register is N · 2^(3pc). Write
r = floor(log₂ N). [Entry.height](../../../Rule30/PentaTollEastStrikeGridFifoCadenceEntry.lean)
gives level r + 3pc. The exact array width is two to the power of
one plus this level. The length of a plain record is

    L = 16 · 2097152 · (50 · 2097152 + 4) = 3518437343100928.

The tape length is (array width + 2) · L + 4194304.
[Startup.parity](../../../Rule30/PentaTollEastStrikeGridFifoCadencePadding.lean)
therefore gives padding d = 2 for even level and d = 6 for odd
level. A third length 10 would satisfy a weaker alignment check.

In the bit-reversed array, shifting the register by 3pc positions
leaves its marker address unchanged. The first 2^r records are
always the same. Let

    b = 11 + d + (2^r + 1) · L.

[Entry.copies](../../../Rule30/PentaTollEastStrikeGridFifoCadenceHorizon.lean)
proves that every compiled input has a matching immediate halt and
a matching infinite loop. Both copies can be arbitrarily large.
The initial rows agree on every site less than b, and all their
orbits agree at every tick t and site j with j + t < b.
In particular a sound common path looking at one cell, or a sound
stationary word with right endpoint j, cannot report until j + t ≥ b.

[Entry.reference](../../../Rule30/PentaTollEastStrikeGridFifoCadenceLimit.lean)
extends the plain records forever, for d = 2 and d = 6. These two
rows keep the exact receiver. After site 11 + d + 2L they repeat
one eastern record of length L. The Lean results `Entry.tests` and
`Entry.characterization` equate the following conditions.

* Neither reference row ever shows the Plate word.
* No compiled input ever has an eligible high whose entire cone lies
  within j + t < b.

Any one eligible high on either reference produces **arbitrarily
late false reports** on arbitrarily large looping examples. This is
a necessary silence condition for this installation. Even complete
silence on both references would leave the later computation open.

### Checking the first two eligible slots

The first 11,534,336 cells of every universal bank have just two
highs, at offsets 0 and 8,388,608. The first 672,987 letters before
the bank are low. [Startup.pair](../../../Rule30/PentaTollEastStrikeGridFifoCadenceEven.lean)
proves this sparse bank shape from the selector lanes.
[Startup.common](../../../Rule30/PentaTollEastStrikeGridFifoCadenceFirst.lean)
then reduces **all** raw pickups in slots 0 through 23 to a finite
eastern patch starting at site 8. Its high offsets are 0, 2 + d,
672990 + d, and 672990 + d + 8388608. All other bits are low.

Run the first six slots with

    python -m research penta_toll_east_strike_grid_cadence --fixed-prefix

| Padding d | Pickups in slots 0–5 | State after slot 5 |
|---|---|---|
| 2 | 000100 | 11 |
| 6 | 000100 | 11 |
| 10, excluded control | 010001 | 0 |

The finite samples come from raw Rule 30 replay. They are external
to the kernel proofs. `Startup.quiet` consumes just the two final
lows for d = 2 and d = 6 and rules out every Plate occurrence before
tick 11,079,585, the earliest report from slot 19. The counterfactual
third case explains why exact padding matters.

For both real paddings the twenty-slot replay also checks slot 19.

    python -m research penta_toll_east_strike_grid_cadence --fixed-prefix --count 20

| Padding d | Pickups in slots 0–19 | State after slot 19 |
|---|---|---|
| 2 | 00010000000001010000 | 11 |
| 6 | 00010000000000010000 | 11 |

[Startup.both](../../../Rule30/PentaTollEastStrikeGridFifoCadenceSecond.lean)
takes the four observed lows in slots 5 and 19 as hypotheses. They
exclude every Plate match before tick 18,419,617. The raw replays
remain external to this kernel proof.

## Replays

Run `python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_cadence`
for the finite route table, gate selection, alarm recurrence and
four-phase rotation. The optional raw replay needs the orbit and
inverse-preload executables.

    python -m research penta_toll_east_strike_grid_cadence --count 4 --gates 11

With a blank eastern patch and a forced grant, the four raw samples
are 0100. The packets follow 11 → 1 → 0 → empty → 0. The full Plate
word matches in slot 3 alone, and the returned packet is the zero
word. This is a physical control for the receiver, separate from the
open question of traffic on the universal input.

With `--count 4 --gates 01`, the same patch and a pass-through gate
give 0001. The first singleton rejects, the live pair is regenerated,
and the second singleton accepts its raw high in slot 3. The full
Plate stays silent in all four slots, as the zero still has to drain.
