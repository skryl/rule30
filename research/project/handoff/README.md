# Rule 30 universality research handoff

**[25 December priorities](december25.md)** · Universality remains open.
A computed product changes a physical register. The [new low digit](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortForward.lean)
controls the same digit 628 ticks later. Seek a second independent
arithmetic instruction that consumes it. For compact inputs,
[the first of two words](../../general/complexity/SUCCINCT_FIRST.md)
solves a PSPACE-complete prediction problem on a prescribed layout.
The expanded program can be exponentially long.

**[24 December priorities](december24.md)** · Universality remains open.
Start with the [two transfers](../../coupler/stripe_select/BANK_RELAY.md)
on a growing register. The next target is to use their result as
a new instruction without losing the other data. A second route
combines a [count with a computed bit](../../bobbin/relay/TWIN_GATED_PARITY.md)
at a moving boundary.

[Two independent readers](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE.md)
can recognize halting for every two-counter program. The cells still
need to signal a genuine visit. [A nonhalting input](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_COPY.md)
copies any fixed neighborhood of a terminal meeting, so look away
from the meeting or change the encoding.

The [archive](../../../wip/finish-dec21/README.md) preserves the earlier
experiments.

**[20 December update](december20.md)** · The
[universal source](../../track/spool/forecast.md) has a one-bit
stop signal and a stationary alarm for each separately installed
rewrite. Removing the external transfer is the priority. Every Weave
input to the smaller `0101` table now has a [verified halting
test](../../track/spool/settle.md). The notes below preserve the earlier
checkpoint.

**17 December 2026 · [Research checkpoint f303b50e](https://github.com/skryl/rule30/commit/f303b50edf655948f4a14bcd88102650eca85547) · Archived snapshot**

**Universality remains open.** The strongest new result for the eight-rule
system follows complete configurations on a restricted family, including
every generation of its repeating branch. A separate tape experiment
uses one marked cell to select an arbitrary stored bit and a fixed
seven-cell word to report it. The next problem is making one computation
choose, write and reuse its own memory as it runs.

[Comparison of approaches](../../../guide/universality.md) ·
[Proof plan](../proof_plan/README.md) · [Study index](../../README.md) ·
[Earlier handoffs](history.md)

## What would count as a proof

Require all four properties on **the same unmodified Rule 30 runs**.

1. Use a fixed universal source with an effective input encoding. State
   exactly which programs and inputs the physical proof covers.
2. Different inputs must change the starting row. Show which generated
   bits cause later physical operations.
3. Rule 30 must grow, rewrite and read back storage without an advance
   capacity or runtime bound. Explain how its contents steer the program.
4. A fixed local alarm must fire exactly on halting inputs. Include
   startup and all ticks on infinite runs. The detector cannot reconstruct
   the queue, certify a guessed history or choose observation times from
   the computation.

Use a finite patch with common periodic exteriors where possible.
A deliberate edit to a running orbit is a **diagnostic**. Keep separate
proofs for the original runs. A moving probe or a scheduled sample can
help identify the representation. Record that cost explicitly.

## Priorities and last results

The rank records the research order. No construction has yet reached
the point where only a universal halt signal is missing. All seven
workstreams are paused.

| Rank | Contributor and machine | Last verified result | Universal source | Physical halt | Next missing step |
| --- | --- | --- | --- | --- | --- |
| 1 | Eight · eight-rule cyclic tag | [Whole tapes and phases](../../track/ride/README.md) through exhaustion or forever on the repeating branch | Yes for the [general compiler](../../../Rule30/DoubleRelayBobbinTrackFixed.lean). The physical program uses payload `01` | Fixed 25 cells on a restricted family | Carry variable-length generated records into further passes without layout space reserved for each pass |
| 2 | Five · five-rule cyclic tag | A [generated high returns](../../bobbin/contact/README.md). [Many pending writes](../../bobbin/chorus/README.md) affect a common detector under individual edits | Open for these five rules | Fixed `011` for four ordinary inputs. The eight-cell sensitivity test is diagnostic | Remove the capacity-dependent delay and make the actual queue state trigger the detector |
| 2 | Logic · five-rule source | [One initial bit](../../bobbin/logic_memory/README.md) selects either of two arbitrary successor states after a delay | Open | Exact source exhaustion criterion only | Reuse the selected state to issue another branch. Resolve the repeated driver's release or lock alternatives |
| 3 | Swift · two counters | [Two-bit addition](../../penta_toll_swift/wake_binary/README.md) repeats every 256 ticks. A low carry can change arbitrarily high digits | Yes for the abstract two-counter model | Moving overflow test | Extend the carry operation to arbitrary width and preserve both counters across zero tests |
| Support | Grid · literal tape | [Programmable gates](../../general/grid_feedback/README.md) use a generated selector twice. [A common switch word](../../general/grid_feedback/MEMORY.md) can distinguish any given pair of records | No | Scheduled output | Compute the switches on the same orbit and make a later write depend on the selected record |
| Support | Lamp · recurring register | [One stationary site](../../general/lamp_column/README.md) reports a recurring decision with a 25-state listener. A [causal path](../../general/lamp_spine/README.md) continues beyond each report | No | Recurring event, 17 ticks of delay | Separate a terminal event from ordinary recurring activity |
| Support | Integration · addressed tape and counters | [One address pin](../../hidden_tile/index/README.md) selects a bit. A [separate generated AND](../../general/counter_branch/README.md) selects two successive storage positions | No | Fixed seven-cell test for the selected bit | Make a generated result choose a subsequent read, then prove the stored value can be changed and read again |

## First experiment to resume

Start from [the eight-rule configuration invariant](../../../Rule30/TrackRideConfiguration.lean)
and [its layout](../../../Rule30/TrackRideLayout.lean). For words of length
`3 × 2^d` the present setup routes the input at zero-based position
`2^(d+1)` directly into a dedicated lane. It determines the answer before
any pass. If it is zero, [the alarm](../../../Rule30/TrackRideInstall.lean)
fires once at `476 + 168d`. If it is one, the source repeats `01` and
the detector stays silent. Thus an infinite trace alone does not establish
a growing queue.

1. Try a pass where generated appendants have different lengths. Use
   the [streamed expansion](../../track/ribbon/README.md) and
   [repeated generations](../../track/graft/README.md) as controls.
2. Identify the next full tape and phase on the same orbit. Check every
   surviving symbol in order, including new appends. Track whether the
   launch layout already encodes the selected path or number of passes.
3. Exhibit an intermediate write whose reversal changes a later command.
   Then prove an inductive transition for the untouched orbit and an exact
   alarm driven by exhaustion. Preserve failed examples with the first
   mismatching cell or source command.

For a smaller integration test, the [stored-tape theorem](../../../Rule30/HiddenIndexAlarm.lean)
accepts exactly when the selected bit is one. The [growing register](../../../Rule30/HiddenIndexRegister.lean)
appears after selection. The input supplies the address. A useful next
milestone is a second read at an address determined by the first result,
with the initial pins and exteriors independent of that result.

## Results that must stay qualified

- The [former eight-rule reduction](../../../Rule30/TrackPairReadSnapshotTheorem.lean)
  proves eventual acceptance with an external procedure. Input can select
  a starting time on [one orbit](../../../Rule30/TrackPairReadSnapshotOrbit.lean).
  The procedure reconstructs a possible computation from width. The
  [Rule 60 control](../../general/rule60_control/README.md) illustrates the
  problem. Keep the universality claim and withdrawn proof off the site.
- [Bounded-window obstructions](../../../Rule30/TrackSnapshotLimitTable.lean)
  concern particular encodings and observers. They do not rule out all
  fixed alarms for Rule 30.
- [Five-rule delayed choice](../../bobbin/hinge/README.md) and [generated
  writes](../../forward_loom_bobbin/dispatch/README.md) use prepared families.
  The separate five-appendant construction cannot establish the source
  power of these five rules.
- [Direct two-counter transfer](../../penta_toll_swift/ripple/README.md)
  returns one bit. Its longer queue loses order after the demonstrated
  count from 0 to 4. The [fourteen-phase comparison](../../general/sparse_tag_frames/README.md)
  has a fixed detector for a decidable table with preloaded comparisons.

## Reproduce this checkpoint

Use `main`, Lean 4.19.0 and the [build guide](../../../guide/build.md).
The repository contains the proof modules, data and tests. No agent
scratch directories are needed.

```sh
lake build Rule30.TrackRideDrive Rule30.BobbinChorusRead Rule30.BobbinLogicMemoryExamples
lake build Rule30.GridFeedbackCapacity Rule30.LampColumnResult
lake build Rule30.PentaTollSwiftWakeBinarySpread Rule30.HiddenIndexRegister
python3 -m research hidden_tile_index 101 1
python3 -m research hidden_tile_index 101 2
python3 -m unittest tests.python.hidden_tile.test_hidden_tile_index tests.python.bobbin.test_bobbin_logic_memory
make research-check
```

The two replays print `No hit through tick 3571` and `First hit at tick
6223`. Only the theorem establishes permanent silence for address 1.

The combined build passed. `tests/Namespace.lean` checked 543,212
theorems, including private lemmas, using only `propext`, `Quot.sound`
and `Classical.choice`. The per-declaration audit ran in two parts,
119,321 entries at `a53f0bbf` and all 1,825 appended entries at this
checkpoint. Run `make proofs` for a fresh complete pass. The build
retains an unused-variable warning in `ForwardLoomBraidBell110EastCatch.lean`.

All 607 Python tests in the 91 new test modules passed, including
the eight opt-in cases run separately. These checks cover the changes
since `0137ddc0`. To repeat them, build the native tools and enable the
long replays and graph search.

```sh
make all
export CLOCK_LIMIT_FULL=1 CLOCK_PASSAGE_FULL=1 CLOCK_PIPELINE_FULL=1
export CLOCK_RECURRENCE_FULL=1 CLOCK_SELECTOR_FULL=1 GRID_DELAY_LONG=1 CANVAS_FULL=1
python3 -m unittest $(git diff --name-only 0137ddc0..f303b50e -- 'tests/python/*/test_*.py')
```

The [test guide](../../../tests/README.md) describes broader checks.
Use `make check` for the full suite. After adding a study, rebuild
the [catalog](../../README.md) and verify the generated indexes.
