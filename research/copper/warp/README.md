# Warp

[Lean entry point](../../../Rule30/CopperWarpExample.lean) · [Main statements](../../../Rule30/CopperWarpResult.lean) · [Schedule](../../../Rule30/CopperWarpBracket.lean) · [Finite replay](copper_warp.py)

Warp gives every **active** two-counter configuration a local witness for halting on the **next instruction**. It works with the real eight-phase Track compiler. A single unmodified Rule 30 orbit carries the literal cyclic-tag table and tape, a three-state Switch and a detector at site 2. The detector runs from tick zero. It reports when the current sample and the sample twelve ticks ago are both zero.

## What the signal says

For arbitrary finite programs and any array level fitting both counters, `Assembly.correct` gives the equivalence of eventual source and tag halting. `Assembly.exactHit` gives the equivalence of the fixed detector and a halt at the next instruction boundary. Hence a physical report always implies eventual tag exhaustion. A later halt can be missed.

The first controller pass doubles the array, generating a broadcast flag if the selected counter is zero. Warp computes that flag from the growth writes, then applies a two-entry table of destination halt bits. Both results appear as single raw cells. The last one drives the site-2 report. The setup uses the starting array and program, without executing the instruction to decide the result.

The Switch has its own encoding of the starting cells. It recomputes the flag in parallel with the compiled trajectory. A wire extracting the flag directly from the newly written tag tape remains open.

## Order on the shared row

1. `generation` and `generatedParse` place the authentic grown array on the moving queue at a unique parse.
2. `stageTimes` places the first Switch read after that parse. `zeroWire` and `haltWire` identify the two contacts.
3. `alarm` gives either the first report at the installed span plus 15 ticks, or silence forever.
4. A later authentic visit is guaranteed on both branches. In a separate diagnostic, flipping the second contact alone reverses the all-time detector outcome and destroys **every** parse at that later command index and date under the original calibration. See `contrast`. This demonstrates shared causal dependence, without claiming the edit redirects the queue to a different legal control state.

The launch delay is the binary clock period times two raised to a static exponent. With array width W, program length L in Track bits and compiler capacity C, the exponent is 256(W+1)LC. The later visit has command index twice that exponent. The bound uses the compiler’s growth on the first two passes, independently of the selected branch. `synchronous` proves equal delays across active inputs at a common level. The patch is finite and extremely large. `encoded` provides fixed periodic exteriors.

## Complete subfamily and remaining work

`Example.complete` has the zero exit of a decrement go to halt. The nonzero exit increments the other counter forever. For this unbounded family the detector is exact for eventual halting. General programs need a fresh witness at every instruction on the same orbit, or a direct connection to the compiled terminal signal. Warp provides one installation.

`python3 -m unittest discover -s tests -p test_copper_warp.py` replays the compact level-zero Switch in ordinary dynamics, with both possible flags, all four lookup tables and separate edited tests. The runner samples immediately before a diagnostic edit. The final sample follows 22 swaps. The compiled queue and long launch bracket are verified in Lean and are outside this small replay.
