# The live debit admits any legal Twin program

The [direct examples](TWIN_GATED_BUNDLE_STREAM.md) extend to arbitrary
inputs and every legal finite prefix of any five-command stream.
If the command sequence is eventually periodic, the initial patch has a
periodic western continuation. Its eastern background is zero.

## What the proof checks

The rear zero test chooses between HOLD and decrementing the front.
An attempted decrement from zero is an underflow. On a legal first
step, a guard reports whether the changed front is zero. The returned
pair still carries the original rear count. Both registers then accept
the Twin commands A−, A+, HOLD, B− and B+.

Each of the five records has a kernel-checked certificate for the
2,619-ray transition. It includes the full 22-trit rear marker.
At the reference tick 28, the k-th cut has front count
B + 138 + 118k + A and rear count 35 + 21k + C, where (A,C) is the
current logical pair and B is the common front bias. The formulas
apply for all legal k. There is no upper limit on the size of a
register.

The entry point is
`Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamShared`.
The main declarations are `Stream.visit` for the physical state,
`Stream.program` for its two-register interpretation,
`Stream.periodic` for the western background and `Stream.shared`
for the two physical readouts on the same orbit.

The front observation uses linear dates. The proved rear dates are
exponential. The executable uses inverse diagnostics for that
measurement on a sampled prefix of tick 28. The record widths and
times are independent of register contents.

The first command depends on the rear. Later command words are
preloaded. This result does not provide a data-dependent interpreter
for a continuing sequence of commands.
