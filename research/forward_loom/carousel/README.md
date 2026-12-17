# Three generated Rule 110 values feed the next update

[Carousel.row](../../../Rule30/ForwardLoomCarouselRun.lean) verifies an
uninterrupted Rule 30 orbit for any requested depth d ≥ 0 and starting
site j. For all k ≥ 0 the orbit has three live bits from layer d at
sites i−1, i, i+1 of a Rule 110 evolution, where i = j+k. The device
uses those bits to compute the answer at i in layer d+1. The two newer
bits remain in the register for the next computation.

Choose d = 1 to read two successive layers. The raw input 00101 produces
111, then 0. Each of the following single changes in a separate
diagnostic run reverses that answer at tick 123799, site −57131.

| Operand changed | Tick | Site | Replacement triple | Answer |
| --- | ---: | ---: | --- | ---: |
| First | 106665 | −49223 | 011 | 1 |
| Second | 114140 | −52673 | 101 | 1 |
| Third | 121615 | −56123 | 110 | 1 |

[Carousel.diagnostic](../../../Rule30/ForwardLoomCarouselFeedback.lean) permits
every replacement triple at every window. If the replacements are
u, v, w and the next two generated arrivals are e, f, the resulting
answers come from (u,v,w), (v,w,e) and (w,e,f). The substitutions set
one physical cell per operand, leaving both other operands and the
entire remaining program intact. A substitution equal to the actual bit
does nothing. [Carousel.unchanged](../../../Rule30/ForwardLoomCarouselGate.lean)
proves this equality for the whole row.

## How the answers enter the gate

[Holly](../../hidden_tile/holly/README.md) provides a register whose three bits
travel together. Its ordinary representation includes additional
data-dependent sites. Editing a single readable digit on that packet
can invalidate the representation. Carousel uses a separate series of
four contacts for each digit. All four display it as site 7 relative
to the moving frame. At the contact selected by the other two bits the
packet has ten known sites and is exactly 515 or 643, low site first.
Only site 7 differs. For phase zero the two extra sites needed to go
back from 643 to 515 follow from a direct 13-tick Rule 30 check.
[The proof](../../../Rule30/ForwardLoomCarouselContact.lean) allows arbitrary
eastern data.

In each of the three rotations, let b,c be the current second and
third bits. The contact that allows replacing the first bit has index
p = 2b+c, starting at zero. The unedited device uses all four contacts
in order without looking up p. For diagnostics the second and third
indices can depend on the earlier edits. After three rotations the
original order is restored. A fixed 42-command sequence computes
(b,c,Rule110(a,b,c)) from the current triple. The final answer can be
sampled at site 7. Another 39 commands clear that position in readiness
for the next arrival.

## What the compiler supplies

The depth is a parameter of the initial program. At depth zero one
copy of each input bit selects between two equal-duration codes at
its turn. At higher depth the source circuit makes repeated queries
to copies of the original input. The compiler supplies all of those
choices in advance. Its only data-dependent case is a single raw bit.
[Carousel.computes](../../../Rule30/ForwardLoomCarouselSource.lean) proves that
each completed source call toggles just the third register bit by the
requested layer-d answer and returns the two older answers unchanged.

The source circuit uses the identity
`Rule110(a,b,c) = c XOR b XOR ((NOT a) AND b AND c)`.
[Two involutions](../../../Rule30/ForwardLoomCarouselLogic.lean) implement
conjunction through their commutator. The source for one new bit uses
12^d raw queries. Copies of an input may occur in adjacent source calls.
The final update uses three actual earlier values. The construction
does not keep the whole evolving line for reuse at unbounded depth.

One elementary command lasts 13 ticks and moves the register six sites
west. Let `L_0 = 57` and `L_(d+1) = 12 L_d + 1854`, where the index denotes
depth. For window k set

    T = 3 L_d + 142 + k (L_d + 1806)

The three inputs are at offsets 4, 6, 7 after T commands. For rotation
r = 0, 1, 2 and contact p = 0, 1, 2, 3 the contact is at offset 7 after
T + 575r + 126p + 71 commands. The output is at offset 7 after T + 1767
commands. After m commands an offset a means physical site a−6m at
ordinary tick 13m.

For an interval of n outputs starting at j the finite version uses raw
sites j−d−1 through j+n+d. The initial patch occupies sites −19M through
9, where M = 2 L_d + 142 + n (L_d + 1806). Both exteriors are zero.
[Carousel.rawOnly and Carousel.bounded](../../../Rule30/ForwardLoomCarouselFinite.lean)
give the dependence and exact outputs. For an infinite line one
western control half-line supports all k simultaneously in the sense
of one continuous trajectory. Readout is an external timed sample at
a moving site. This circuit by itself supplies no physical halt alarm
or proof of universality.

## Direct replay

    make preload_fast orbit_fast
    python -m research forward_loom_carousel 00101
    python -m research forward_loom_carousel 00101 --replace 101
    python -m unittest discover -s tests -p test_forward_loom_carousel.py

The native replay tests all eight replacements on the same original
trajectory up to the edited pin. A longer check reads the next two
overlapping windows. The timings above are the verified bounds, and
cost increases steeply with depth.
