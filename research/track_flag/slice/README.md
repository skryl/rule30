# A fixed test on the last consecutive path bits

A reader can start from its initial state **for every query**. It only needs the recent raw cells along the [Cluster path](../cluster/README.md). There is no need to carry the verifier state from a previous tick or tell the reader when a packet begins. The absolute clock still selects the path and the length of the sample.

Fix either full eight-phase interpreter, its strobe exponent b, and a nonnegative integer m. Write \(L(t)=\lfloor\log_2 t\rfloor\), \(L(0)=0\), and \(L^j\) for j successive applications. For an ordinary unedited Rule 30 orbit with initial row X, take one raw cell per tick,

\[
 f(i)=\operatorname{run}(X,i)\bigl(\operatorname{Cluster.address}(b,m,i)\bigr).
\]

The same path works for every source table and input. It advances zero or one cell to the right each tick. Its offset from the eastern edge never increases and eventually leaves each fixed offset behind.

For a query at t, set \(n=L^{m+1}(t)\). Present the finite [Solo reader](../slate/README.md) with

\[
       f(t+1-n),\,f(t+2-n),\ldots,f(t)
\]

in order, starting cold. **Use only the output on the final bit.** The empty list gives false. There are no time codes, position flags, packet annotations or gaps between samples. The same test works for every m once the interpreter is fixed.

[Slice.atTick](../../../Rule30/TrackFlagSliceResult.lean) proves that this answer equals the scheduled Cluster query at every ordinary tick. For every two-counter table, starting state and cutoff C, [Slice.cm2 and Slice.twinCM](../../../Rule30/TrackFlagSliceResult.lean) prove

\[
 \bigl(\exists t>C,\ \operatorname{test}(\operatorname{suffix}(m,f,t))=\text{true}\bigr)
   \quad\Longleftrightarrow\quad \text{the source machine terminates}.
\]

Thus a single positive answer certifies termination. A single negative answer does not rule it out.

## What a late observer needs

If raw observations are available starting at any tick r, suppress answers until \(r+L^{m+1}(r)\). From then on, [Slice.since](../../../Rule30/TrackFlagSliceReader.lean) shows that the entire requested list is available. [Slice.online, Slice.safe and Slice.tail](../../../Rule30/TrackFlagSliceResult.lean) give exact agreement with the scheduled listener, no false positives, and reports after every cutoff on terminating inputs.

A query involves n consecutive observations and n finite-state transitions. The [Solo state bound](../../../Rule30/TrackFlagSoloBound.lean) is 92 bits for the first interpreter and 81 for the twin. The list fold also retains the last output bit. These counts exclude the fixed read-only tables, clock and storage of past observations. An observer may start collecting at the beginning of the desired interval or replay a saved suffix. A request made only at t requires access to earlier samples whenever \(n>1\).

For fixed m, computing the path and sample length takes a fixed number of word operations with binary lengths and shifts. The history length still grows without bound. Even the first active group begins at a tick with more than \(2^{64}\) binary digits. The startup bound gives no deadline for a positive answer. This remains an external moving observation result. A fixed physical halt flag remains open.

## Why the exact length matters

A cold start midway through a packet can create a false positive. In the reduced replay for the one-rule cycle \(1\to001\to01\to1\), starting at slot nine and ending at slot 24 gives an apparent success. Including slots zero through eight suppresses it. Arbitrary shorter suffixes are unsafe.

The proof accounts for all the intervening ordinary ticks.

1. [Mark](../../../Rule30/TrackFlagSliceMark.lean) forces each opening marker into a translated epoch by finding a pause in the path. [Report](../../../Rule30/TrackFlagSliceReport.lean) rules out combining markers from different slots.
2. [Delay](../../../Rule30/TrackFlagSliceDelay.lean) and [Slots](../../../Rule30/TrackFlagSliceSlots.lean) identify every possible transfer and the exact bit consumed. Between transfers the packet buffer stays unchanged.
3. [Blocks](../../../Rule30/TrackFlagSliceBlocks.lean) shows that a delivered rectangle cannot straddle a group boundary. Starting the group with an empty packet buffer suffices.
4. [Range](../../../Rule30/TrackFlagSliceRange.lean) places the start of a suffix ending at any possible report after the previous group's last transfer and early enough for the current group's first opening. [Raw](../../../Rule30/TrackFlagSliceRaw.lean) recovers exactly the Cluster answers even on unsuccessful trials.
5. [Reader](../../../Rule30/TrackFlagSliceReader.lean) implements the cold list fold and proves its length and startup guarantee. [Result](../../../Rule30/TrackFlagSliceResult.lean) specializes the criterion to both universal compilers.

## Checks

~~~sh
lake build Rule30.TrackFlagSliceResult
python -m unittest discover -s tests -p test_track_flag_slice.py -v
~~~

[track_flag_slice.py](track_flag_slice.py) takes a callback for a raw cell at an absolute tick. The [tests](../../../tests/python/track_flag/test_track_flag_slice.py) check the exact access interval, late joining, final-bit semantics and the packet truncation hazard. Small ordinary orbits exercise the dormant path. Positive examples use reduced physical windows with long blank intervals compressed and coasts omitted. The Lean proof covers the complete ordinary-tick evolution.
