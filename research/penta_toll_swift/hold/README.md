# One eastern pickup, three internal uses

[Hold.Fits.triple](../../../Rule30/PentaTollSwiftHoldRun.lean) holds one actual
eastern bit across three [Swift](../overview/README.md) slots. The same
bit really appears at site 4 at each slot boundary. The western
schedule may use it on any subset of those visits and update the
phase separately on each. The hold, phase changes and detector run
on one ordinary Rule 30 orbit with no edits or supplied values.

For the fixed CM2 interpreter, the [western loader](../boot/README.md)
now supplies the entire first queue pass. Only subsequent transport
of the outgoing lamps remains open. A smaller alternative uses
32 sites per initial Triad token and requires a periodic filter
that excludes unreachable addresses. A raw test below finds a
false high in the earlier version of that installation.

The [finite search criterion](../sparse/README.md) allows
a fresh eastern patch at every horizon, subject to one common
limit on the number of edits for that input. The
[open-turn experiments](../grow/README.md) test ordered
physical returns on shorter counter programs.

## A real three-use register

One slot takes L = 139,074 ticks and one group takes 3L = 417,222.
Write X(t,i) for the ordinary orbit. Group zero starts with both
bits low. For every g > 0 and each r in 0, 1, 2,

    X(L(3g+r), 4) = X(417222g−344, 220).

The right side is the [Eye](../../penta_toll/eye/README.md) pickup before the
group. The other two slots use protected flights. They need no
further eastern input. Each slot may independently suppress the
logical operand while leaving the physical bit in place. The next
phase is q XOR (admitted AND toggle).

Each slot still writes the three Swift taps at site −1, at offsets
5, 8 and 69,545. The [two extra headers](../../../Rule30/PentaTollSwiftHoldKey.lean)
for later slots avoid alarm address 2 and preserve the two operands.
The following lists use incoming order 00, 01, 10, 11 for (q, b).

| First header | Code | Packet addresses | Tap at 5 | Tap at 8 |
|---|---|---|---|---|
| Dark | 383139 | 0, 4, 1, 3 | 0 | 0 |
| Branch | 281871 | 0, 3, 1, 4 | 0 | q AND b |
| Reused burst | 165060 | 0, 4, 1, 3 | b | b |

[The second turn](../../../Rule30/PentaTollSwiftHoldPair.lean) maps each
address to the next slot's packet and keeps the whole remaining
western supply. The program may repeat with any period divisible
by three, giving [a finite installation](../../../Rule30/PentaTollSwiftHoldPeriod.lean).
[The detector](../../../Rule30/PentaTollSwiftHoldWatch.lean) checks every
tick, including the later slots. The 39-tap sensor at −5,590 and
the spatial plate at −23,669 have identical start times.

## Return at regular dates

Write P for the fixed 9^36-slot address period and W for the initial
Triad word. The [admission schedule](../repeat/README.md)
enables at most one slot per group. A group is enabled when at
least one of its slots is. Only that slot consumes the held value.
Let k count physical output taps at site −1, starting at zero.
The return of tap k now targets group P/3 + k. The western program
handles exactly which of its three visits receives the copy. The
timing and value of a returning tap do not depend on its token.

[Single.echo](../../../Rule30/PentaTollSwiftHoldLine.lean) turns this one
arrival into the old threefold hold, including on the preload.
[Hold.stationary](../../../Rule30/PentaTollSwiftHoldStation.lean) then
identifies eventual and arbitrarily late detection with CM2
termination, conditional on these arrivals. Both source and
destination of each proposed transmission are ordinary cells of
the same orbit.

### Literal initial flags

All interpreter instances start at the same entry address with Y
zero. [The 16 possible initial symbols](../../../Rule30/PentaTollSwiftHoldAlphabet.lean)
consist of eleven X symbols and the five positions of the Y block.
Reserve sixteen consecutive sites for each period, starting at 8.
The first |W| periods are blank. In period |W| + i, raise the flag
for W[i]. Follow the 32|W| cells with zeros.

For group g form j = 3g + 2. If its address is one of those sixteen
symbols and j modulo P equals that symbol's root, take the flag
at site 8 + 16 floor(j/P) + rank at tick zero. Otherwise take the
western tap numbered max(g − P/3, 0). Tap zero is always low.
The source rule has no tests involving the input length. For each
enabled g > 0 the remaining hypothesis is the equality

    X(417222g−344, 220) = X(date(g), place(g)).

[Literal.inside](../../../Rule30/PentaTollSwiftHoldLiteral.lean) proves
at least 300,000 ticks of travel time beyond the source's distance
to site 220. This allowance alone gives no delivery guarantee.

### A false high and a tighter schedule

The first six groups with a blank eastern cone give the following
[raw check](penta_toll_swift_hold_literal.py). Use the full interpreter
schedule for the first 18 slots. The next three slots, 18 through
20, include its first admission at 20. All six pickups and all six
corresponding register readings were high. In particular,

    X(2,502,988, 220) = X(2,503,332, 4) = 1.

The required source at group 6 was X(5, −1) = 0. This contradicts
the arrival requirement whenever the literal east is blank through
site 2,503,208, including |W| ≥ 156,451. The contradiction uses a
raw numerical replay and the finite light cone. The replay itself
is outside the Lean proof.

[Prune.reduction](../../../Rule30/PentaTollSwiftHoldPruneLine.lean) uses a
different western program with the same period and 32|W| eastern
cells. Start with the sixteen possible root residues. For every
residue j kept so far, examine each tap i in 0, 1, 2. If the
static action could make this tap high on a true input in either
phase, also keep

    (9j + 3i + tritAt(j)) mod P.

[Reach.least](../../../Rule30/PentaTollSwiftHoldReach.lean) proves that
the resulting schedule is the least set closed under these rules.
It may still overestimate what a particular computation can reach.
The [finite path test](../../../Rule30/PentaTollSwiftHoldPaths.lean) is a
definition for the proof. Expanding a P by P matrix is impractical.

[Prune.enabled, bound and quiet](../../../Rule30/PentaTollSwiftHoldFirst.lean)
identify the first permitted slot in every period as exactly
25,453,526,127,320. Earlier slots are guaranteed to have low
admissions and low outgoing lamps on every orbit of this receiver.
No return is assumed for that conclusion. The proof tracks the
start of each base-nine frame through a completion and through
wraparound. The old false high cannot enter at slot 20 under
this schedule. Transport on the retained slots remains open.

### An affine sequence of earlier samples

[Affine.reduction](../../../Rule30/PentaTollSwiftHoldAffine.lean) uses another
finite installation. Roots end in 20 modulo 81. Their groups are
therefore g = 27i + 6. The periodic selector reserves a subset of
these for the eastern preload. For i > 0 the potential source is
site 5,632,498i − 59 on tick 5,632,496i − 65. Its leftmost initial
ancestor is 6 + 2i. [Right-to-left preparation](../../../Rule30/PentaTollSwiftHoldPreload.lean)
fixes each chosen bit and leaves every later sample unchanged.
The destination has exactly 2,503,332 ticks of extra travel time.

The resulting eastern patch has 4(P/81)|W| cells. This is 27 times
smaller than the [initial proposal](../../../Rule30/PentaTollSwiftHold.lean)
with a sample at every group. The latter placed each candidate
east source on the fastest possible left-moving ray.

## Two limitations of direct copying

[Ray.invisible](../../../Rule30/PentaTollSwiftRay.lean) rules out direct
influence from the two outermost right ancestors of a pickup, at
any lookback of at least twelve ticks. At eleven ticks before a
low-phase pickup a fixed eight-bit table of sites 222 through 229
already gives the answer. At twelve ticks before a high-phase pickup
the answer is precisely the negation of site 230. The next two sites
to its right are irrelevant in both cases. This is a dependence
claim. A common earlier cause could still make a source and
destination agree.

[Ray.standard and Ray.boundary](../../../Rule30/PentaTollSwiftRayStation.lean)
apply the bound to both the original Swift timing and the first
held timing. Replacing the proposed fastest-ray sample and the
entire east from its western neighbor onward cannot change that
pickup. The two installations with extra travel time avoid this
particular obstruction.

[Port.Runs.tracks](../../../Rule30/PentaTollSwiftShift.lean) gives a different
restriction. Suppose an orbit reproduces the seven cells 215 through
221 of the externally assigned Swift film along a translated path,
with jumps of at most two sites per tick. At an open pickup, sites
216 and 218 have opposite levels. This forces the shift across
that update to be zero. The intended value must already be the
ordinary next bit. The argument even works with just the two
adjacent frames at each open pickup. It leaves open a moving
detector that needs only its own observation and a processor
with different internal coordinates.

## Physical tests

```sh
make all
python3 -m research penta_toll_swift_hold 00
python3 -m research penta_toll_swift_hold 01
python3 -m research penta_toll_swift_hold 00 --trit
python3 -m research penta_toll_swift_hold 00 --flip 1
python3 -m research penta_toll_swift_hold_literal --x 3
# The full 18-slot negative control can take many minutes.
python3 -m research penta_toll_swift_hold_literal --cold
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_hold*.py' -v
```

The six-slot fixture uses a common western program and eastern
words that differ only at site 9. Slots 0 through 2 start with a
low held bit. The next group receives its bit at tick 416,878.
The three-use version toggles the phase twice before testing it
in the final slot. In the single-trit version, only the last use
is enabled. A separate diagnostic flips the pickup at site 220.

| Mode | Initial east | Flip | Site 4 in slots 3–5 | Nine taps | Alarm |
|---|---|---|---|---|---|
| Three uses | 00 | no | 111 | 111010001 | 706,605 |
| Three uses | 01 | no | 000 | 000000000 | none |
| Three uses | 00 | yes | 000 | 000000000 | none |
| Three uses | 01 | yes | 111 | 111010001 | 706,605 |
| Last use | 00 | no | 111 | 000000001 | 706,605 |
| Last use | 01 | no | 000 | 000000000 | none |
| Last use | 00 | yes | 000 | 000000000 | none |
| Last use | 01 | yes | 111 | 000000001 | 706,605 |

The six-slot schedule is a short receiver test. The literal script
checks the static positions of the interpreter's initial flags.
Neither check supplies the unbounded return path.
