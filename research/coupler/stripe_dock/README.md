# A receiver that can wait forever

The [two-stage handoff](../stripe_splice/README.md) needed the smaller
address when preparing the receiver. Here the receiver and everything
west of it can be installed **before either address is known**. It
reuses a local countdown through an arbitrary number of idle rounds.
One distant high changes the physical exit after those rounds.
A six-cell window can recognize the decision without counting rounds.

## An exact first marker

Use an alternating west, high at even sites. At sites −55 through 9
place this fixed word in increasing site order.

    10001111001100001010010110101011110011011110100000110101000100100

Starting at site 10 repeat `001010` to the east. Set site 10 high.
The receiver now holds `10`. For nonnegative integers a and b, set
sites `34+12288a` and `35+12288b` high. No other changes are needed.

At **every tick t starting at zero**, inspect sites t−2 through t+3
in increasing order. Stop reading at the first of these two words.

| First word | Comparison | First bit | Physical delay |
| --- | --- | --- | --- |
| 010010 | a ≤ b | 0 | 4 ticks |
| 111010 | a > b | 1 | 8 ticks |

The first match occurs at `t = 20 + 6144 min(a,b)`. The reader never
needs this formula. Starting at the match, sites t−7 and t−6 first
become `01` after the indicated delay. That movement happens even
without a reader. The marker contains the bit controlling the motion.

With **both address highs omitted**, neither marker can occur, ever.
With just the high at `34+12288q` the first marker is `010010` on tick
`20+6144q`. The initial rows in this test differ at exactly one cell.
The no-message run continues counting indefinitely.

[Result](../../../Rule30/CouplerStripeDockResult.lean) contains
`Rule30.WriteChain.Dock.absent`, `detector`, `comparison` and `witness`.
These are claims about the first appearance in the specified moving
window. Occurrences at other positions are outside the criterion.

## Why an earlier occurrence is impossible

In the frame moving east one site per tick, each cell updates from
itself and its two eastern neighbors. The receiver's two cells have
known histories until the first write, independently of how long the
wait lasts. [Shield](../../../Rule30/CouplerStripeDockShield.lean)
propagates this agreement to every western cell. At tick 14 the
relevant idle history has an exact 27-bit description. It returns
after 2,048 ticks. The 6,144 ticks between eligible addresses preserve
that phase.

[Early](../../../Rule30/CouplerStripeDockEarly.lean) checks the
initial fourteen ticks. [Glyph](../../../Rule30/CouplerStripeDockGlyph.lean)
rules out both markers throughout the idle period by exact binary
iteration and hence for an unbounded wait. At the first command,
[Patch](../../../Rule30/CouplerStripeDockPatch.lean) identifies sixteen
nearby bits. [Marker](../../../Rule30/CouplerStripeDockMarker.lean)
allows **all four assignments** to the two additional bits needed by
the six-tick cone. Both words are absent through the first five ticks
and the correct one occurs on the sixth. These finite calculations are
kernel-checked parts of the infinite proof.

## An arbitrarily long second operation

The single-decrement version above has the short marker. More generally
choose any m ≥ 0 and load a countdown with `n=3m+1` decrements. The
receiver is at `10+12m`. A sufficient address spacing in slots of
twelve sites is `N = 2^(26+12m)`. Shorter verified periods work too,
including N = 1024 when m = 0.

At times `U = 14+6Nj` through the first contact, each copy of the
returning preparation launches a countdown. In the silent case this
happens for every j. Until contact the stored result is 1. At contact
the write is `A XOR (B OR [a≤b])` for local bits A,B. On that turn
an input changing the written bit makes the first difference in the
protected region travel one cell west on each of `4+2n` consecutive
ticks. At count zero it chooses the 4 or 8 tick exit.
[Path](../../../Rule30/CouplerStripeDockPath.lean) proves this even
after arbitrarily many idle returns.

For finite inputs, the carrier clears to the east and every fixed
suffix in the eastgoing frame eventually repeats. The entire verified
sequence of turns through contact therefore recurs, with a sufficient
period depending on the last occupied address. The growing western
word on the same orbit continues executing operations at unbounded
depth. Its whole row need never reset.

The local returns have a finite, periodic mechanism. The comparison
is between addresses present in the initial patch. Independently
writing the next address from the growing western word and using
that new address for another comparison remain open. The marker
reports one comparison. It does not establish universal halting.

## Replay

    lake build Rule30.CouplerStripeDockResult
    make orbit_fast
    python3 -m unittest tests.python.coupler.test_coupler_stripe_dock
    python3 -m research.coupler.stripe_dock.coupler_stripe_dock 1 2

The native replay reads every window and separately checks the
physical movements. Addresses 1 and 2 give the first marker at tick
6,164 with delay 4. Reversing them gives delay 8 at the same tick.
The tests also compare the reference and native engines for short
runs. They perform no interventions.
