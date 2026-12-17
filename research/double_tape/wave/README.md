# A joint-zero answer writes infinitely many rays

Import `Rule30.DoubleTapeWaveInput`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave`.

The [panel](../panel/README.md) compares an endpoint at distance
parameter m with a scheduled opening n ≤ m. Its arithmetic instruction
subtracts [n = m] from an arbitrary natural b. The final borrow
q = [n = m and b = 0] has two effects on the same orbit.

* Every sufficiently low moving ray receives a conditional XOR.
  This includes all sufficiently deep bits of an unbounded clock register.
* At a fixed physical site the first occurrence of **0011101110**
  is followed by exactly q. This gives a one-site temporal decoder
  that does not need the read date.

Only the first tag counts. The theorem does not exclude later tags.
The clock register continues to count elapsed time. These stores do
not yet return an updated arithmetic operand to an instruction head.

## The moving write

Use the coordinate j for the physical site j+t at tick t. In this
frame each cell updates by XOR with the OR of its next two cells.
Start a zero-extended borrow at j. The bit at j+1 must be high.
The 16 cells below j hold 4882 in little-endian order. Each eight
ticks another such block is exposed 16 rays lower.

`Tail.steady` proves that after three blocks the 16 cells beginning
at the advancing command equal 0x5722 if q is zero and 0x05ff if
q is one. The proof checks all 32768 upper words with the guard set.
All later blocks give exactly the same respective word.

For each ray r < j−48, `Tail.write` gives a time t and bits a and e
depending only on the residue of r−j modulo 16. At t the stored bit
is a, the actual neighbor OR is e XOR q, and at t+1 the stored bit
is a XOR e XOR q. The latency satisfies

    j−r ≤ 2(t+1) ≤ j−r+15.

`Tail.edit` changes just the command on the live row at any later
eight-tick boundary. This reverses every such future write below the
next three stages. `compare` also gives this effect from a single
initial marker clear with b = 0.

`Edges.memory` applies to any finite patch between the lower borrow
profile and upper period-101 stock. At epochs 808·m the first w
phase digits decode m modulo 2^w for every w. The right tail returns
on every dyadic multiple of 808. The period-4064 lower tail cannot
return on any such multiple, since a further dyadic multiple shifts
its phase by 3232, changing an explicit site. Thus each dyadic period
has a new rightmost differing ray. `launch` and `Tail.contactAll`
locate the conditional writes on these physical register rays.
Their addresses may differ between two initial inputs.

## The stationary bit

Write w for the base-four width of b, with zero using one digit.
A common delay parameter d can serve any b and n satisfying

    509(w+505n+1)+514 ≤ d.

`source d b n m` translates the panel by 8d sites to the right.
For d a multiple of 51308 both periodic tails have fixed phases
independent of the inputs. `budget b n` is a sufficient such multiple.
The only endpoint edit is at site 202+3636m−8080n+8d.

| Physical time at site 0 | Observation |
| --- | --- |
| 0 through 8d+201 | Exactly the same reference trace for every permitted b, n and m |
| 8d+192 through 8d+201 | First occurrence of 0011101110 |
| 8d+202 | The joint-zero bit q |

`source.receive` proves the whole trace assertion. `source.toggle`
clears a single additional marker for m > n, leaving the later marker
in place. This advances the endpoint to n, keeps the whole prefix and
changes the answer to [b = 0]. `source.accepts` removes the date
entirely from the decoder.

`sync` checks a 4352-bit segment of the zero profile at all eight
phases, reducing its periodic continuation modulo 508 blocks of
eight cells. The tag is possible in the tested region only at
distance 17 and phase 7. The eight-tick translation then proves
`firstTag` at arbitrary distance. Before arithmetic has finished,
the original station lies far enough inside the prepared lower
material to have the very same reference trace.

## Reproduction

```sh
lake build Rule30.DoubleTapeWaveInput
python3 -m unittest discover -s tests -p 'test_double_tape_wave.py'
python3 -m research double_tape_wave 0 1
python3 -m research double_tape_wave 0 1 --shorten
```

The last two commands produce (12458, 0) and (12458, 1).
They check all three finite tables, build an exact row and replay
site zero through the answer. Direct replay uses the smaller sufficient
delay with n = 0 to keep the quadratic light cone manageable.
`source` uses the aligned delay by default. Its finite inverse stops
once the context matches the periodic continuation below the old
patch, and otherwise uses the proved seam bound. Tests also compare a
delayed n = 1 input to the independent finite panel compiler.
