# One-cell recording of the universal queue

[Needle](../strike_grid_needle/README.md) removes the added
register field and limits movement to zero, one or two sites per tick.
The earlier layouts and shared recording algorithm are described here.

[Sync.detects](../../../Rule30/PentaTollEastStrikeGridFifoCadenceSync.lean)
proves an exact late-listener theorem for the ordinary Rule 30 orbit
of the eight-rule Latch.Fixed queue. One predetermined path samples
one cell per tick. A fixed algorithm accepts a finite list of these
bits. It receives no other arguments, even when the recording begins
at an unknown time.

For every source program p, configuration s and starting tick c,

* Every accepted recording certifies that the two-counter source halts.
* If it halts, every sufficiently long recording starting at c is
  accepted. This includes starts after the terminal cycle has begun.

The Lean statement lives under
`Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader`.

    (∃n, Sync.read (segment (Sync.recording p s) c n) = true)
        ↔ Halts (Two.step p) (Two.stopped p) s

**Limits.** This is a passive, stateful observer. Recording length,
memory, arithmetic and processing time are unbounded. The sampling
address is input independent and can jump long distances. There is
no speed bound and no proof of a fixed raw halt word. In particular,
the stationary Plate on this same installation continues to respond
to its own pickups. A proof that they are precisely the terminal
signal is still missing.

## Physical installation

The seven-slot western controller, packet and eastern blank remain
as in [Cadence](../strike_grid_cadence/README.md). Starting at
site 8 a new finite prefix precedes the unmodified literal Latch.Fixed
queue. The prefix describes the *initial* register U of the universal
interpreter. Each binary digit b in most-significant-first order is
written as 1b, followed by a single terminating 0. Zero consists of
that terminator alone. For a code of length m, bit i occupies offset
6i² in a 6m²-bit field, with zeros elsewhere. The literal queue begins
at site 8 + 6m².

[Overlay](../../../Rule30/PentaTollEastStrikeGridFifoCadenceOverlay.lean)
proves that the original periodic west works for any finite prefix at
most as long as the literal tape. [Compact](../../../Rule30/PentaTollEastStrikeGridFifoCadenceCompact.lean)
recovers the tape from U. [Scatter](../../../Rule30/PentaTollEastStrikeGridFifoCadenceScatter.lean)
checks the width bound and proves the isolated header readings. The
longer western return used in the moving clock proof is an odd multiple
of the original period. It changes no physical bit. No future commands
or halt guesses are supplied.

## The first path and the queue test

For tick t put a = floor(log₂ t) with log₂ 0 defined as 0. Set
k = max(0, a − 2^floor(log₂ a)). The relative ray is floor(k/2)
for even k and −floor(k/2) for odd k. The ordinary path uses

    x(3i) = 8 + 6i² + 3i
    x(t)  = t + ray(t)      otherwise.

At tick 3i, for each header bit i, every cell east of its initial
site in the relevant cone is blank. The raw sample therefore equals
that header bit. At all other ticks the path walks through dyadic
blocks. [Reader.planning](../../../Rule30/PentaTollEastStrikeGridFifoCadenceRays.lean)
gives a later sample on any chosen ray j at any specified time
residue modulo any power of two.

The [scanner](../../../Rule30/PentaTollEastStrikeGridFifoCadenceScan.lean)
locates moving clock taps by finding the first changed ray from east
to west. A late sample at the correct residue gives exactly the
required physical bit. [Stream](../../../Rule30/PentaTollEastStrikeGridFifoCadenceStream.lean)
uses these readings to calibrate the moving clock, advance the two
hands from real queue heads and read two simultaneous tap values.
The two original taps are sampled at separate congruent times.
[Reader.command](../../../Rule30/PentaTollEastStrikeGridFifoCadencePathReport.lean)
equates the positive test to the actual eight-rule queue reaching
the exact terminal seed. This matches only the phase-zero start of
the forty-command terminal cycle.

[Receipts](../../../Rule30/PentaTollEastStrikeGridFifoCadenceReceipts.lean)
lists every stream index used by a candidate command and its history.
[Clip](../../../Rule30/PentaTollEastStrikeGridFifoCadenceClip.lean) checks
that all of them are present before accepting. This prevents incomplete
recordings from using low defaults as evidence. The algorithm queries
the observed bits throughout. It does not run the two-counter source
to obtain the answer.

## Starting late

[Flags](../../../Rule30/PentaTollEastStrikeGridFifoCadenceFlags.lean)
proves that any low at time 6i on the first path gives U < 2^i.
The reason is that every binary digit still in progress contributes
a high at its first position. Such a low is available after every
cutoff because the installed patch is finite on the right.

[Archive](../../../Rule30/PentaTollEastStrikeGridFifoCadenceArchive.lean)
uses the resulting finite set of possible settings only to bound
the replay period. For a relative ray j and clock exponent E, any
exponent e ≥ E + d + max(0,−j) + 1 suffices, where d is the moving
queue origin. Each bit at (s, j+s) then repeats at
(s+2^e v, j+s+2^e v) for every natural v. The proof uses return of
the entire eastern ray and causality, so the sample need not be a
command or tap. [Late](../../../Rule30/PentaTollEastStrikeGridFifoCadenceLate.lean)
reconstructs a finite original prefix from these actual later bits.
`Reader.lateDetects` uses the known starting tick of the recording.

## Recovering the starting tick from the bits

[Idle](../../../Rule30/PentaTollEastStrikeGridFifoCadenceIdle.lean) constructs
a fixed table of 3,670,016 western addresses. During each phase the
interval from −11,010,048 through −3,670,016 contains a low. If it
were all high, a whole cone would force a low at its center one
western return later, contradicting the return. The table uses the
first such low counted from the right. It depends only on the
seven-slot west. At every 524,288-tick boundary, packet sites 0 and
1 read 01. Site 1 remains high for the following tick by Rule 30.

[The synchronized path](../../../Rule30/PentaTollEastStrikeGridFifoCadenceMarks.lean)
uses these addresses in priority order.

| Tick condition | Sample site |
|---|---|
| t mod 7 = 3 | First path x(t) |
| t mod 7 = 5 | t + ray(t) |
| t or t−1 equals 3,670,016 · 2^r for a natural r | 1 |
| All other ticks | Western low table at t mod 3,670,016 |

The test for a power of two uses a floor logarithm. The varying
address calculation needs a fixed number of integer operations
and at most one lookup. Bit complexity still depends on t.
[Seven](../../../Rule30/PentaTollEastStrikeGridFifoCadenceSeven.lean)
reserves residue 5 for every replay request by using 2³ ≡ 1 mod 7.
Residue 3 suffices for the width bound. Data bits cannot form 11.
Exactly the clock marks give consecutive highs, including throughout
startup. Two consecutive such markers at relative offsets a and b
give the starting tick b−2a. The first visible pair can be at any
level, so a recording may begin halfway through an earlier marker.
`Sync.origin` proves uniqueness and `Sync.acquired` proves eventual
acquisition. The final test combines these with the same replay
algorithm as for the known starting tick.

## Small checks

    python -m research penta_toll_east_strike_grid_path 37
    python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_path

The demo samples exact Rule 30 cones for an isolated finite header.
Register 37 yields 1110101110110 and decodes to 37. The tests also
check both calendars, the two-high packet contact and acquisition
from a synthetic recording starting inside a clock mark. These are
small component checks. The full universal simulation and western
lookup table are handled by the proofs.
