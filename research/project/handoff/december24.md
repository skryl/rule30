# Rule 30 universality priorities, 24 December 2026

**Universality is open.** The [21 December handoff](december21.md)
left a candidate transfer from a zero test to the next count. The
[199-ray bridge](../../general/lamp_stop/CARRIER29_RIM_DUET_BRIDGE.md)
now proves that transfer. It can repeat one bank indefinitely with finite
control. The challenge is to reuse a decision while preserving access to a
growing store.

This review starts at [`ead65d228`](https://github.com/skryl/rule30/commit/ead65d228bc7db370bbe23bddef2f7bd60d19da8).
The priorities below rank the gaps in the simulation. Each proposed test
is a research target.

## 1. Make a stored result control a later write

The [protected register](../../bobbin/logic_return/PrimeFork.md) has
arbitrarily many levels. A [finite script](../../bobbin/logic_return/PrimeScript.md)
can change a selector, use the current address for a gate and leave the
final result in a protected digit. The gate consuming the independent data
bit does not yet feed the selector.

**Next test.** Vary one data bit while holding the control cells fixed.
Prove that the computed value changes the next protected write and that
the remaining higher digits still decode correctly. Seek a return to the
same input format so a single controller can do this repeatedly without
a new packet for every step.

## 2. Reuse a routed instruction after the alarm

[Route](../../general/lamp_stop/CARRIER29_RIM_DUET_ROUTE.md) picks an
instruction using the input weight and a computed Boolean selector.
The first of two fixed local words reports the selected bit `p`.
On the same orbit the [next gate](../../general/lamp_stop/CARRIER29_RIM_DUET_FAN.md)
gives `(!p) AND q` for the selected operand `q`.

**Next test.** Have that first result act on an arbitrary sequence of
later operands, with a timing invariant that survives every intervening
record. Then use a new result to choose another address. A scan that
eventually visits every record still needs a proof of which result is
used and how the controller restarts. Keep single-site edits separate
as causal tests.

## 3. Remove the reload from the eight-rule simulation

The [fixed source](../../track/spool/forecast.md) has a precise halt bit
at offset 162,321 in each selected strip. A physical board displays one
rewrite and can report this bit at a stationary receiver. The proof for
successive operations reloads the board. Separately, [four 96-tick commands](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorMemoryGate.lean)
preserve a common 35-ray representation of two live bits.

**Next test.** Derive the next command from the evolving data while
retaining the other live bit. To close the gap, each rewritten word must
supply the next strip and alarm input on the original Rule 30 orbit.
Prove silence between valid reports as well as correctness on a rewrite.

## 4. Reuse the five-rule count after the emitter disappears

The [five-rule queue](../../bobbin/logic_return/CyclerTwinStreamRepeat.md)
can use a generated length to select a continuation. A [second count](../../../Rule30/BobbinLogicReturnCyclerTwinPulseTransfer.lean)
can now use the bank left after the emitter is consumed. For a positive
multiple of five, the second test uses the quotient modulo five.

**Next test.** Obtain a repeatable relation between successive banks,
including the remainder and termination cases. Check whether a single
initial queue can issue commands from arbitrarily many digits. These are
source-model questions. A physical simulation would still need a
preserved encoding and an exact halt event.

## What counts as a proof?

Use an established universal model and cite its universality theorem.
Give an effective encoding of programs and inputs as finite changes
between fixed periodic backgrounds. Prove in Lean that autonomous
Rule 30 evolution preserves the simulated configuration for every step,
including access to unbounded storage. Prove that a specified observable
event occurs if and only if the source halts, with no timeout or external
updates. A fixed local word is sufficient. Another event needs an equally
precise recognition rule and a proof excluding false positives.

The [prediction results](../../general/complexity/POSITIVE.md) and
[finite experiments](../../../tests/README.md) are useful independent
checks. A family of circuits sized for a chosen running time cannot by
itself establish this halting equivalence.
