# A protected first sweep and fixed restart

[Boot.autonomous](../../../Rule30/PentaTollSwiftBootSweep.lean) executes
**one complete Triad pass** of the fixed interpreter on arbitrary
finite words. It writes the entire next generation on ordinary
Rule 30 lamps and produces the correct alarm during that pass.
The input fixes the starting symbols. The west programs their
arrival times and the rules for processing them. It never has
to compute the next generation.

[Short.fixedStation](../../../Rule30/PentaTollSwiftBootShortFixed.lean)
restarts after this pass with a single fixed periodic west for
all programs and inputs. The initial word affects only a finite
patch. One physical equality per three-slot group remains open.
A [smaller test receiver](../loop/README.md) demonstrates
a single positive-polarity return on unedited orbits.

## The shorter construction

Let W be the initial Triad word, P = 9^36, L = 139,074 ticks and
N = P|W|. [Short.trial](../../../Rule30/PentaTollSwiftBootShort.lean) uses
one period per symbol, beginning immediately. Its finite nonblank
region lies in [−LN, 8). The west loads a group for each root.
Only the chosen slot of each root admits the symbol.

Run the trial for LN ticks. Save sites 0 through LN+7, inclusive,
and install them against the common western supply with blank
cells to their east. The patch has **8 + LN cells**. For comparison,
the longer construction below needs 8 + L(P + 9N) cells.
[Short.restart](../../../Rule30/PentaTollSwiftBootShort.lean) proves the
entire new orbit equals the continuation of the auxiliary
infinite orbit. Its western period is independent of W. This is
a finiteness proof with impractically large constants.

Write X for the new orbit. For any orbit Y define its lamp k to be
site −1 at tick L floor(k/3) + offset(k mod 3), where the three
offsets are 5, 8 and 69,545. Without any return hypothesis,
[Short.writes](../../../Rule30/PentaTollSwiftBootShortFixed.lean) proves
that the first 3N lamps of the finite trial, interpreted using
the fixed labels, give exactly the whole next generation.

[Short.Match](../../../Rule30/PentaTollSwiftBootStream.lean) asks for the
following one-bit equality at every k, starting with zero.

| Receiver | Required value |
|---|---|
| Site 4 of X at tick 417222k, k < 3N | Lamp k of the finite trial |
| Site 4 of X at tick 417222k, k ≥ 3N | Lamp k − 3N of X |

The next two slot readings of site 4 are already equal to the
first, unconditionally. The [raw equivalent](../../../Rule30/PentaTollSwiftBootRaw.lean)
for CM2 inputs only needs to check groups with `listen k = true`.
In those groups read site 220 at tick 417222k − 344 instead.
In every other group both sides are forced low. Under the remaining
equality the full labeled FIFO law holds. The fixed detector reports
eventually, and also arbitrarily late, exactly when the CM2 instance
terminates. The [one-bit path](../../../Rule30/PentaTollSwiftRepeatPathBoot.lean)
uses the same hypothesis. Its time-dependent position is periodic
and independent of the input and history.

### Physical constraints

Even an immediately terminating instance needs an unbounded supply
of returns on this schedule. [Short.pressure](../../../Rule30/PentaTollSwiftBootPressure.lean)
proves that Match forces infinitely many high site-4 readings,
arbitrarily long runs of low groups and nonperiodic complete time
histories at sites −1, 4 and 220. East of site −1, every adjacent
pair contains at least one site with a nonperiodic history.

[Short.memory](../../../Rule30/PentaTollSwiftBootMemory.lean) compares two
frames of the same restarted orbit. For any width u and starting
threshold, it finds later groups a < b with identical listening
schedules and identical cells at all sites below 8 + u. Both
registers remain low for d > u groups. Their entire west and
eight-bit packets still agree at each of those group boundaries.
At group d each receiver listens. One reads a low at site 220 and
the other reads a high. A path of locally sensitive disagreements
leads there from a site at least 8 + u in the two initial frames.
The proof gives b − a ≤ (P/3)2^u and d ≤ (P/3)2^u + u + 1.
This is a necessary condition for the proposed infinite return.

## The longer construction with a fixed offset

[Boot.fixedStation](../../../Rule30/PentaTollSwiftBootFixed.lean) uses a
fixed delay in the auxiliary coordinates. It also restarts against
the common western background.

### What the initialization does

A [held group](../hold/README.md) occupies three slots
of L = 139,074 ticks each. The western control can now
[prescribe](../../../Rule30/PentaTollSwiftBootPair.lean) either value in
advance, or pick up a fresh bit from site 220 at 344 ticks before
the group begins. Prescribed groups use the protected packet
return at the end of the preceding slot. Their first header
uses a quiet address, including when the phase and bit are both
high. Each of the three register readings at site 4 is real.
The [alarm proof](../../../Rule30/PentaTollSwiftBootWatch.lean) includes
every tick of initialization.

For the fixed interpreter let P = 9^36 be the slot period, W the
initial Triad word, N = P|W| and D = P + 9N. The western loader
prescribes all groups before slot D.

* Before N every register is low.
* In each period starting at N + Pi the root of W[i] receives
  a high, held for three slots. The static admission rule accepts
  the one slot carrying that symbol.
* The remaining groups stay low until D. This is the first period
  in which a western echo could return.

After D the [fixed periodic menu](../../../Rule30/PentaTollSwiftBootTable.lean)
opens only groups that can receive a western echo under the
[static reachability test](../hold/README.md). Every other
group is forced low. In particular, no eastern flag has to load
an initial symbol. On every input, the entire negative half-row
at slot D and at every whole period later is the same fixed west.

### Computing the patch

Let T = LD. The auxiliary infinite row used above may have a
western period depending on W. [Boot.restart](../../../Rule30/PentaTollSwiftBootRestart.lean)
avoids computing or retaining any such background.

1. Construct the first D western slot loads on sites −T through
   −1 with the starting packet on 0 through 7. Use zeros elsewhere.
2. Run ordinary Rule 30 for T ticks. Keep the interval from 0
   through T+7 as the input patch.
3. Place this patch at 0 against the fixed west and follow it
   with zeros.

The backward cone from a nonnegative site at time T reaches no
initial site below −T. The patch is therefore exact. Sites from
T+8 onward stay blank at the restart. The negative sites match
the fixed west by the restored supply invariant. Consequently
the entire new orbit equals the suffix of the auxiliary orbit,
starting at tick T. This equality has no arrival hypothesis.

The input patch has exactly 8 + LD cells. If H = LP, the fixed
western data and one copy of its left period cost at most H + 2^(2H)
additional cells. Even the patch size is impractical for the full
interpreter. These are finiteness bounds.

### Exact remaining return problem

Write X for the restarted orbit. Lamp k is the raw cell at site
−1 at tick L floor(k/3) + offset(k mod 3), with offsets 5, 8 and
69,545. The fixed predicate listen(k) tests the group for a
possible western echo. Let B = 3D − 3N = 3P + 24N.

[Boot.Transit](../../../Rule30/PentaTollSwiftBootTransit.lean) requires
the following for every k with listen(k). The cell X(417222k−344, 220)
must equal

* lamp 3N + k of the finite initialization if k < B, or
* lamp k − B of X if k ≥ B.

The first range refers only to cells computed before the restart.
The schedule is periodic in groups with period P/3. B is a multiple
of that period. In the auxiliary coordinates the same condition
is simpler. For each live lamp k ≥ 3N, its one pickup is at group
P/3 + k. The [equivalence](../../../Rule30/PentaTollSwiftBoot.lean) also
proves the corresponding bit appears at site 4 in all three
slots, including for low lamps.

If the returns hold, the stationary 39-tap detector at −5,590
and the spatial plate at −23,669 agree at every tick. The plate
appears iff the CM2 instance terminates, and the taps then report
arbitrarily late. The recurrence result makes the time shift safe
even if a positive report occurred before the restart.
