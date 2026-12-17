# A final phase after arbitrarily many complete rewrites

The cyclic tag program **(0, 01)** has a family with an arbitrary
binary label and arbitrarily many generations of rewriting. The
first vertical `00` at **site −26** occurs exactly when the queue
eventually empties. The detector runs from tick zero and has no
access to the label, phase, pass number or observation schedule.

## What the program writes

Let R = `010`, P = `01`. Choose k ≥ 0 and any nonempty binary
label w. Write the input in phase zero as

```
R^(6 × 2^k) (0 w₁) (0 w₂) … (0 wₘ)
```

One source command consumes the first symbol and advances phase.
A one appends the rule at the old phase. Let H be the number of
ones in w. The installer uses the literal letters of w.

* Every two copies of R consume six commands and write one R.
  Each `0b` writes P if b is high. After the entire initial word
  is gone the queue is R^(3 × 2^k) P^H, again in phase zero.
* Each of the next k full passes halves the number of R blocks
  and **writes the H pairs again**. Every copy of P has gone through
  a new pair of commands by the next pass. The prefix is now R³.
* The next pass writes `01001` followed by H zeros, in phase one.
  Consuming that tape leaves `001` in phase H modulo two.
  Another two commands leave a single generated one in that phase.

The singleton is at command

```
J = 36 × 2^k + 2m + (2k + 3)H − 2.
```

If H is even, the next two commands write one zero and then
empty the queue. If H is odd, the one writes P and the tape
alternates between P and `1` forever. These are
[complete source sweeps](../../../Rule30/CompassQueueFlareDriftCrossFoldSource.lean),
[terminal commands](../../../Rule30/CompassQueueFlareDriftCrossFoldReduce.lean)
and [exact dates](../../../Rule30/CompassQueueFlareDriftCrossFoldResult.lean).
In particular, toggling any one label bit reverses the answer.

## One physical orbit

Split w into an eastern prefix u of length m₀ and western suffix v.
**Choose m₀ = 1 for all nonempty labels.** A wider bank is also
valid when u contains zero or an odd number of ones. The bank's
actual output records whether any slot is occupied. On this domain
that is the phase contribution of u. The parity of v is unrestricted.

The [installer](../../../Rule30/CompassQueueFlareDriftCrossFoldCode.lean)
places k m₀ empty delay records ahead of the m₀ eastern records.
Each record stores one bit of u. Each western Duet pin takes a
bit of v. A final NOR against a low pin drives the
[Hub receiver](../../cyclic/scan_hub/README.md). One contiguous finite patch
begins at site 42 between common periodic exteriors.

Number the regenerated queues i = 0,…,k. Set N = (k+1)m₀ and
let O be the Hub input site. At each simultaneous storage tick

```
Tᵢ = 221N + 14076 i m₀ + 471
```

the eastern record h, numbered from zero, is at

```
z = O − 149 − 14076 k m₀ − (221N + 14076h + 486) + Tᵢ.
```

Its occupancy is the raw bit at z. If occupied, sites z−2 and z−1
literally read `01`. [Storage](../../../Rule30/CompassQueueFlareDriftCrossFoldStorage.lean)
identifies these pairs with the eastern part of every regenerated
queue. The fixed R prefix and the contribution from v in that
theorem are supplied by the source formula.

At T = 213 + 14297N + 9|v|, site j = O − 7|v| holds the phase,
and site j−7 holds one. These cells represent the exact remaining
singleton at J. On a separate copy, flipping **only site j at T**
reverses the all-time outcome. The [terminal theorem](../../../Rule30/CompassQueueFlareDriftCrossFoldTerminal.lean)
proves the first report on a firing branch and perpetual silence
on the other, including the change of phase in either direction.

## Replay

For k = 1, w = `101`, the two complete passes finish at commands
42 and 64. Their eastern pairs appear at ticks 913 and 14,989.
Command 86 is the singleton, with phase zero at site 280,655 at
tick 28,825. The tape empties at command 88. The first double
zero ends at tick 911,867. Reversing the phase silences it.

```sh
make orbit_fast hidden_tile_pin
python3 -m research compass_queue_flare_drift_cross_fold 1 101
python3 -m research compass_queue_flare_drift_cross_fold 1 101 --flip
python3 -m unittest tests.python.compass_queue.test_compass_queue_flare_drift_cross_fold
lake build Rule30.CompassQueueFlareDriftCrossFoldTerminal
```

**Scope.** The number of passes is set at installation. The eastern
storage uses a recurrent moving record. The construction proves
its raw readings and the final phase decision. It does not implement
a general tape or independently compute each new R prefix in space.
The detector date depends on geometry. It need not scale with the
actual number of commands, which varies with the label.
