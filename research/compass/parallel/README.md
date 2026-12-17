# Read several past answers on one row

Import `Rule30.CompassParallel`. The main theorems are `Parallel.many`
and `Parallel.growing` in `Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write`.

One [stationary scanner](../write/README.md) writes a bit at site 296
on every pass. Select a very sparse sequence of passes. At each selected
pass **every selected answer so far appears at once**. The newest is at
site 296. Each older answer has a separate, explicitly known address
to the right. Each answer then drives a physical zero test.

## Two versions

* `many` takes an arbitrary finite list of bits, represented by
  `b 0` through `b k`. At each selected visit, the program writes
  the specified bit. Other visits run the sample command. The initial
  row is a finite patch against the same period-101 and blank tails
  for every list. This is a very large finite encoding.
* `growing` takes one initial word and a fixed program. Its one orbit
  has these simultaneous readbacks for **every** k. The bits are the
  actual answers of this program. Choosing an ultimately periodic
  program keeps the left side ultimately periodic. This version gives
  no promise that every desired bit sequence will occur.

In either version, setting all the answer sites simultaneously to
arbitrary replacement bits on a diagnostic copy makes every zero
test report the complement of its replacement. The tests have disjoint
incoming cones. The ordinary run needs no writes after initialization.

## Where and when to look

Choose r so all sites strictly beyond r are initially zero. In `many`
we use r = 202. In `growing` we use r = 202 + floor(log₂ w), taking
log₂ 0 as zero. Define

```text
v₀ = 0
Tᵢ = 2634 vᵢ
vᵢ₊₁ = vᵢ + 2^(r + Tᵢ + 4097)
```

On the row at tick Tₖ + 953, read site 296 + Tₖ − Tᵢ for each i ≤ k.
This gives the bit at site 296 at tick Tᵢ + 953. Advance 838 ticks
and look at site 150 + Tₖ − Tᵢ for the zero test of that bit.

The proof uses the [right-moving recurrence](../../quad/rising/README.md) to
duplicate a half-row starting at site −4096. `copied` composes these
duplications. `read` propagates agreement within the light cone.
`parallel` uses locality to prove the simultaneous replacement test.

The first gap alone is at least 2^4299 passes in the finite construction.
This is an existence result. It gives simultaneous access by an outside
reader. A program that chooses an old address and routes its contents
back to the station on demand remains open.
