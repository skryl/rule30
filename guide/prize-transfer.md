# Which universality proofs apply at the center?

[Prize results](../PRIZES.md) · [Proof index](proofs.md) · [Five routes to universality](universality.md) · [Original proof plan](../PROOF_PLAN.md)

Fix `x(i) = [i = 0]`. The observation in all three prizes is
`c(t) = run x t 0`, with **every** tick counted. A useful transfer has to
preserve the seed, the observation site, the sampling times and the
resources being measured. We can also use a theorem proved for arbitrary
rows. Its hypotheses must then be established on this orbit.

## What transfers

| Source proof | How it enters a prize argument | Remaining limitation |
| --- | --- | --- |
| [Carrier](../Rule30/Carrier.lean), [Clock](../Rule30/Clock.lean), [Counter](../Rule30/Counter.lean) | `read_eq` identifies `read t k` with position `k−t`. `flip` and `preserve` give exact phases and an orthogonal family. [Discrepancy](../Rule30/PrizeDiscrepancy.lean), [bias](../Rule30/PrizeBias.lean) and [predictor bounds](../Rule30/PrizeTap.lean) transport these clocks to the center with a path-dependent XOR. | `scan` visits all words on a list of moving taps. It gives no cancellation of the XOR accumulated along a path to site zero. |
| [Clock guards](../Rule30/Clock.lean), [short stationary alarms](../Rule30/Plan/ShortAlarm.lean), [front](../Rule30/Front.lean) | The predecessor of a ready tap is low. Its successor latches high. One side of the tap carries an equal pair in every late row. [Window bounds](../Rule30/PrizeWindows.lean) and [tap savings](../Rule30/PrizeTapWindows.lean) combine markers, `advance` and `stripe` to force both center colors. | The waiting time still depends on the starting time. Logarithmically many visits do not give positive density. |
| [Pinned](../Rule30/Plan/Pinned.lean), [preimage masks](../Rule30/CenterMasks.lean), [packed words](../Rule30/Plan/Packed.lean) | A sustained high locks a checkerboard to its right. The [five-pair certificate](../Rule30/PrizePin.lean) and [shield](../Rule30/CenterShield.lean) tighten restrictions on a repeated word. [Gap](../Rule30/PrizeGaps.lean) and [train](../Rule30/PrizeThree.lean) certificates keep both choices for the exterior bit at each step. | Success means forced behavior even under that additional freedom. A surviving mask may represent an impossible sequence of exterior bits. |
| [Stationary recurrence](../Rule30/Plan/Recurrence.lean) | `finite_seed` gives arbitrarily late simultaneous `11` at each fixed pair, including `(−1,0)` and `(0,1)`. The equality obstruction also explains why a high plateau must end. | These are **spatial** pairs. Alternation at a single site is compatible with this conclusion. |
| [Other alarms](../Rule30/Plan/OtherAlarm.lean) | `boundary` and `silent_prefix` model an autonomous half-line under a missing pair. [Boundary](../Rule30/PrizeBoundary.lean) recovers the exact one-bit forcing for general traces. [Survivors](../Rule30/PrizeSurvivors.lean) and [compatibility](../Rule30/PrizeCompatibility.lean) bound exceptional left prefixes. | Density zero among varying initial rows allows individual exceptions, including a candidate packed state reached at any particular time. |
| [Reader](../Rule30/Reader.lean), [light cones](../Rule30/Locality.lean) | `flip_front` and `light_cone` let us realize the [extreme neighboring variations](../Rule30/PrizeSharp.lean) on finite seeds. The front also distinguishes substrings of the center paired with its left neighbor. | `build_reads` programs an arbitrary finite trace by **changing** the seed. The individual extremizers need not occur on the prize orbit. |
| [Two expanding fronts](../Rule30/Edges.lean) | `repeats` bounds a time-homogeneous observer with `m` states and the two outward views by `m · 2^span` states. [Sequential prediction](../Rule30/PrizeLinear.lean) charges the views to that budget. | The center is inside the cone. An arbitrary program given the binary index is outside this observer model. |

### Why the moving counter alone is insufficient

For a tap at moving coordinate `r` and an endpoint `r+2j`, start at
site `−j` at time `r+j` and follow the rightward light ray for `j`
steps. Rule 30 copies its left input XOR the OR of its other two
inputs. Thus

$$
c(r+2j)=\operatorname{read}(r+j,r)\ \mathbin{\mathrm{XOR}}\ P_r(j),
$$

where $P_r(j)$ is the XOR of those OR terms. Dropping this term would
spuriously turn the fixed center into an exactly balanced counter tap.
For instance, the coincidence at `j = 0` is automatic for every `r`.
The later endpoints require a proof about $P_r$.

Two paths ending on the same parity class let us cancel their common
center. [The tap notes](../PRIZE_TAPS.md) give exact joint counts of
the differences and a squared-bias inequality that includes the center.
The inequality still allows an arbitrary constant center paired with
suitably chosen correction streams at the level of these identities.

## What requires a change of experiment

The [universality program](universality.md) asks for an encoding of
program and input, autonomous evolution, and a reliable halt detector.
Even a complete construction would allow many different initial rows.
Predicting a member of that family and predicting the one fixed
sequence of the prizes have different quantifiers.

| Family reviewed | Available signal and obstacle to transfer |
| --- | --- |
| Cyclic tags, [Bell](../COMPASS_BELL.md), [Queue](../COMPASS_QUEUE.md), [Siren](../COMPASS_SIREN.md) | [Three readings](../Rule30/CompassBellTrio.lean) classify an instruction at a qualified launch. The launch time and site depend on the computation. Queue uses moving probes and position or timing information. Siren's persistent stop symbol is on a logical tape. Each uses a programmed initial row. |
| [Seal control](../Rule30/CompassSealControl.lean), [finite moving monitors](../Rule30/CookMonitorSearch.lean), [restricted Queue alarm](../Rule30/CompassQueueMaskCode.lean) | An external history check can also succeed on a growing solid interval. The monitor obstructions assume particular installed layouts. Stationary alarms in restricted families use their own initialization and capture rules. None supplies a cost model for arbitrary algorithms computing `c(n)`. |
| Two counters, [walk](../Rule30/WatchHeadWalk.lean), [nine-cell gauge](../Rule30/WatchHeadGauge.lean), [input dependence](../Rule30/WatchHeadGaugeBits.lean) | The walk visits counter pairs. The gauge reads exhaustion of a running balance along a moving detector on programmed cards. This balance counts the program's increments and decrements. It has no proved identification with the accumulated center signs. |
| [Diophantine search](../Rule30/Diophantine.lean) and [transformation cost](../Rule30/TransitCost.lean) | An arithmetic test and the task of scheduling every candidate on a single trajectory are separate. `Transit.Time.lower` charges the width of an exterior realizing all actions on a block of bits. It says nothing about the number of operations for one prescribed output sequence. |
| Growing words, [steering](../Rule30/QuickLibrarySteerHeard.lean), [landing](../Rule30/MotorLanding.lean) and [motors](../MOTOR_TRIPLE.md) | A genuine fixed-site word detector exists for a restricted machine. A signed input can travel from unbounded distance. The common history in `Landing.history` and the delivered bit in `loaded` belong to specially prepared seeds. |
| Recurrent memory, [writes](../PORT_WRITE.md) and [shuttles](../QUAD_SHUTTLE.md) | Recurrent physical updates and transport do not supply an address or a readout at the origin of the single-cell run. Unbounded storage somewhere in the cone is compatible with a simple observed bit. |

The [interrupted work](https://github.com/skryl/rule30/tree/0223116/wip)
was reviewed separately. Its synchronous Bell heads, Siren drafts,
moving bracket threshold, steering registers and offline detector replays
retain the seed or readout issues above. They are research leads outside
the library build. The historical universality branch was already an
ancestor of the integrated baseline, [77a3b04](https://github.com/skryl/rule30/commit/77a3b04).

## Reproducing the review

Run `make proofs` for the library and its axiom audits. After that,
`lake env lean tests/PrizeReview.lean` traverses each imported Rule30 module
and inspects the elaborated types and bodies of its declarations.
`make prize-review` also builds the library first. The table gives the
module, declaration, direct type references and direct body references.
The search includes the single seed, its packed implementation, the clock
and `Center.single`. Compiler-generated declarations are included.

This is a reproducible inventory of **direct** references. Wrappers may
hide a dependency and generic row lemmas can have none. The proof
families above were reviewed separately against their hypotheses.
The inventory cannot establish that every possible future reduction
has been considered. The kernel checks formal derivations in the build,
independently of the applicability judgments in this guide.
