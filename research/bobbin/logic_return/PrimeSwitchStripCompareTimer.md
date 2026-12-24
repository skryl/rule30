# A comparison that reloads its own timer

A 21-cell packet performs a short comparison, uses its answer to
write an independent target and restores the packet with a newly
computed program and timer. This repeats indefinitely. The timer
is restricted to **zero or one**. The adjacent word can be arbitrarily
long and grows on every return.

## Four independent pins

Use the [moving register](PrimeSwitchStripWire.md) at the west end,
then any finite payload, then the following packet and a blank east.
The western exterior is the usual period four ending in a high at
site −1. The register starts at site 0.

```text
B S 1 R 00001 C 00111100001
```

`B` is the writable target, `S` the program, `R` the zero flag and
`C` the hold pin. Each changes one literal cell. Take the program
cell as the reference position `i` for this round. For a payload
of length `n`, the first reference is `12+n`.

## Comparison and release

Read site `i+4` at ticks 2, 3 and 4 of the round. These are exactly
the [comparison codes](PrimeSwitchStripCompare.md) with the western
count zero. The third bit `A` is the answer, `S XOR R`.

| Timer | R | First code | Second code | Release tick |
|---|---|---|---|---|
| Zero | 1 | 10 followed by NOT S | — | 9 |
| One | 0 | 00 followed by S | 10 followed by NOT S | 17 |

The second code, when needed, appears at site `i+12` on ticks 10
through 12. At release tick `t` the three sites starting at `i+t`
contain `S XOR NOT D, D, D`, where `D = (R equals C)`. The new
zero flag `D` is also present at site `i+11` at tick 9 and site
`i+19` at tick 17. At tick 256 it is in the next timer pin.
It determines the next release delay.

[Timer.reads and rewrites](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareTimer.lean)
check all sixteen states in the Lean kernel.
[Timer.compare, delayed, emit, controls and repeated](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareTimerOrbit.lean)
give the actual coordinates and indefinite iteration.

## The physical write

With `C=0`, let `g=16` if the timer started at zero and `g=18`
otherwise. At tick `g` the four cells starting at `i+g−1` hold

```text
B   NOT A   0   1
```

The original target is back in place immediately before the gate.
One Rule 30 tick later the two middle cells contain
`B XOR NOT A` and `A`. Both values survive to the next round at
sites `i+255` and `i+256`. Thus the answer changes the target if
it was false, and becomes the next program bit in either case.
The flag toggles. The pair `S R` increments modulo four.

With `C=1` the entire packet returns unchanged. In both modes, the
next round starts at tick 256 with reference position `i+256`.
No phase, gate or return requires an external write.

* [Timer.writes, retainedWrite, feedback and cycle](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareTimerGate.lean)
  connect the actual gate inputs to the next instruction.
* [Timer.interface, programRay, flagRay and live](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareTimerReuse.lean)
  establish the shared comparison codes and causal paths. Flipping
  only the initial program pin changes the answer, the target after
  the gate and the next comparison. The two targets agree immediately
  before the gate. Changing the initial zero flag transmits a separate
  difference along the ray carrying the reload.

## Memory and limits

The interval between the register and target gains 384 cells each
round. For fixed pins and initial length, that interval alone
distinguishes all original payloads at any round.
[Timer.controller, retained and session](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareTimerMemory.lean)
prove the growing storage and the simultaneous write at its end.

The packet shares the short comparison interface with the
[two-timer walk](PrimeSwitchStripCompareLoop.md). It has its own
encoding. This construction does not reload either of that walk's
arbitrarily large timers. The packet has period dividing four rounds
by `Timer.bounded`. Its motion at speed one to the east keeps the
growing western payload from controlling the next instruction.

## Independent replay

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_timer 8
```

[The replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_timer.py)
checked the full interval at every return, both physical codes,
the release and both sides of the gate. AVX-512 replay of the default
row reached 3,079 storage cells at tick 2,048. The release delays
alternated between 17 and 9. [Tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_timer.py)
cover all sixteen pin settings and two distinct payloads through
sixteen rounds.
