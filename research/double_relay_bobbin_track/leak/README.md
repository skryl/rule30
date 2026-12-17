# What the Quiet appointment already specifies

At command k let T be the appointed Quiet **head** tick, including any
missed opportunities. For the preceding port use one plus its firing
tick. Starting at k equal to the original tape length, the real head is

```
1 XOR bit(k+1, T+2)
```

where bit zero is least significant. This uses neither rule table nor
initial tape nor retry count. It includes the empty zero continuation.
It limits the interpretation of the [appointed beam](../beam/README.md)
and [two-way relay](../relay/README.md). Their single-cell
diagnostics prove physical causation on those prepared rows. A date
computed from earlier reads can still disclose the entire intended answer.

## Exact phase

Write W for the initial tape numeral in little-endian order, V for the
remaining numeral and R for the total retry count through k. Set
`M = 2^(k+1)`. The [Quiet clock](../quiet/README.md)
gives the exact integer identity

```
(T+2) + 2W + 1 = M (2 + V + 2R).
```

The remainders of `T+2` and `2W` modulo M sum to M−1. The corresponding
quotients sum to `1+V+2R`. Therefore

* The first k input digits are `(M−1−((T+2) mod M))/2`.
* At every k the current head is `1 XOR bit(k+1,T+2) XOR bit(k,W)`.
* Once k reaches the initial width, W is exactly recoverable and
  `V = floor((T+2)/M)−1−2R`. With no retries the appointment supplies
  the entire current numeral. Recovering any trailing zero count still
  requires length information.
* Beyond those widths, two appointments have the same T modulo 2M **iff**
  they have the same W and head. This holds across different programs
  and different retry counts. On the bare orbit the physical coordinate
  pair determines k because the tap is strictly decreasing.

[QuietLeak](../../../Rule30/DoubleRelayBobbinTrackQuietLeak.lean),
[QuietLeakPhase](../../../Rule30/DoubleRelayBobbinTrackQuietLeakPhase.lean) and
[QuietLeakExact](../../../Rule30/DoubleRelayBobbinTrackQuietLeakExact.lean)
prove these formulas. [QuietLeakPort](../../../Rule30/DoubleRelayBobbinTrackQuietLeakPort.lean)
applies them to the fixed receiver and the three-contact latch window.

For example, rules 00001 and 00000 on tapes 10 and 01 both present an
appended bit at command 6. Its two dates are 379 and 249. Their predicted
heads are 1 and 0. Each extra retry adds 256 ticks here. In contrast,
0000001 and 0000000 can present opposite **original** digits at the same
tick 253. Also, arbitrary missed opportunities can obscure higher bits.
Starting from 1 at command 1, appending 101 with no retries and appending
1 with two retries give the same appointment but numerals 5 and 1.

## Even with separate warmup

Suppose any Rule 30 installation is eventually blank on the right.
At time T it supplies a cell at J, with exactly the standard reference
pair east of J at the tap distance for k. Let A be J−T. The entire initial
suffix strictly above A is then fixed. The bit later presented at J is
already a signed copy of initial cell A. Its polarity is the reference
pair's tap at age `2^(k+2) − (T mod 2^(k+2))`.

The reason is left permutivity. The rightmost difference between two
finite-right rows advances exactly one site per tick. Compare with a
time-shifted reference that has a low at J and the same whole eastern
suffix. Opposite answers force that same distinguishing ray at every
earlier and later tick. No assumption about how initialization selected
the appointment enters this argument.

[QuietLeakBack](../../../Rule30/DoubleRelayBobbinTrackQuietLeakBack.lean) proves
the signed-copy law. [QuietLeakSpare](../../../Rule30/DoubleRelayBobbinTrackQuietLeakSpare.lean)
gives a necessary escape. If the initial aperture A agrees and the answers
differ, then some **permanently different** ray lies farther east than
the whole common interval just above J. In particular a shared J+1 cell
requires at least offset 2. This does not preclude other physical clocks,
variable eastern suffixes or control on an unappointed trajectory.

Run `python -m research double_relay_bobbin_track_leak` for the paired examples.
