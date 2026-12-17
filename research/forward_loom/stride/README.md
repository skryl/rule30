# The same physical contact tick for every branch of Duel

`Rule30.SparseTag.Sync` gives a second timing construction for the
[Duel family](../duel/README.md). The 14-cell input frames are

```
(E if b else D)  U^(m+1)  D  U^n  E.
```

For a fixed chronological length N = 14(m+n+4), every split and
both leading frames now reach the sampled generated Queue head
at **one common ordinary Rule 30 tick**. Flipping b changes the
entire row at that tick in just one cell. `commonContact` proves
this with the actual clocks.

The detector tests `0011` on sites −2 through 1 every tick, from
time zero. It responds precisely when m differs from n or b is
one. Equality with b zero stays silent forever. `tie` proves both
directions of the one-cell intervention at the common tick.
`exact`, `nonregular`, `simulation` and `initialized` refer to the
original marked cyclic tag program on this family.

## What the installer does

Use the [three weights](../weights/README.md) for each possible
middle position and leading frame at length N. Let C be three times
the product of all these strobe counts. This is a length-only
calculation. With P = 2^28, the common tick is T = P C.
Replace the Duel allowance B(N) by R = C B(N). As before, let
σ be the length-dependent polarity for address a = 3(N+3).
The eastern and western distances are

```
j = 2(R+m) + σ
k = 2(R+n) + σ.
```

The rest of the physical input is a template chosen by N and
the literal bit b at input position 10. Its phase is

```
launch(a,[b]) + (2^(a+2) − 1) C.
```

This use of b is explicit. At fixed length the two templates
differ in phase by exactly 2^(a+1). The finite patch uses the
zero continuation during inverse preparation. The detector,
its tick rate and the fixed tails are unchanged. The first hit
on positive inputs is at

```
T + 15 + 286 min(j,k) + (53 if m = n else 42).
```

The two input rows can differ below the tap before T. `ray`
identifies their exact rightmost difference at every tick.
At T all differences except the tap disappear, by `exchange`.

## Why there is still an external clock

The original raw Queue strobe count A for each branch satisfies
A ≡ 3 modulo 4. Every initial packed word starts with zero, and
the destination launch is a multiple of four. There are two
candidates per split, giving C ≡ 3 modulo 4. Thus f = C/A is an
integer congruent to one modulo four.

For the moving Queue interpretation only, use a strobe every
P f ordinary ticks. `Fast.Clock.sameTap` and `sameTable` prove
that **every odd multiplier** preserves tap locations and the
literal header. At the destination launch the multiplier f
also preserves the low a+2 binary places. This suffices for
the entire upper contact, since higher rays repeat with periods
dividing 2^(a+2). `Layout.identical` then uses right-bounded
injectivity of Rule 30 to lift equality back to tick zero.

Consequently `calibrated` identifies the complete installed row
with the one obtained by loading the full raw word at phase
f × launch(0,w). `active`, `loaded`, `moving` and `endpoint`
put the parsed states, actual launches, sampled tap and detector
on one orbit. `chronology` shows that in the D branch with
unequal counts, the first moving mark follows T and precedes
the stationary alarm by at least 42 ticks.

The input-specific multiplier belongs to the passive reader.
Its choice carries information about the launch age. The theorem
`differentRates` proves that changing b changes this clock period. The
physical input uses a length-specific common schedule, two
independent counts and the original leading bit. The test does
not discover an unknown launch time, monitor later heads
without bound or establish universality.

## Checks

```sh
python -m research forward_loom_stride 8
python -m unittest discover -s tests -p 'test_forward_loom_stride.py'
```

The tests compare the arithmetic construction with the direct
launch formula for every split at each of five lengths. For
eight frames the time has 5,167 binary digits and the distance
has 158,792. The full orbits are proved symbolically in Lean.
