# A conditional instruction that reloads its own arithmetic writes

One finite Rule 30 seed runs the following two-counter loop for any
initial X in {0,1} and any natural Y. The test and both instruction
exits have distinct physical labels. Both exits recur indefinitely.
The test controls a write on two adjacent Y sites. Both written
digits reappear as operands of the next command.

| Label | Instruction | Next label |
|---|---|---|
| test | DECJZ X | addY if X was positive, reset if zero |
| addY | INC Y | test |
| reset | INC X | test |

[The source trace](../../../Rule30/DoubleRelayJointProgram.lean) uses the
ordinary [two-counter semantics](../../../Rule30/TwoMachine.lean). Four source
steps take 512 ticks, restore X and increase Y by one. Every instruction
is observed. Y grows without a capacity parameter in the seed.

Two encodings illustrate different properties. The first has an
all-precision odometer readout from individual taps. The second lets
one independently flip X or either live Y write, preserving an exact
counter interpretation indefinitely. It uses the position of the
western edge for the high part of Y.

## The physical command

Ray j at tick t means physical site j+t. Write A for ray −1 and B
for ray −2. At a test, X is bit q on ray 3. The twenty rays 0 through
19, packed least significant bit first, have word `0xebc93 + 8q`.
Everything farther east is blank. Rays below −2 are arbitrary.

[The exact return](../../../Rule30/DoubleRelayJointBank.lean) follows by eight
packed evolutions under the moving rule `s ^= (s >> 1) | (s >> 2)`.
The eastward dependence in these coordinates makes the calculation
valid for every possible lower half. Lean checks the finite table in
the kernel.

| Delay | Physical values in moving coordinates |
|---:|---|
| 0 | q on ray 3, A on −1, B on −2, ray 0 high |
| 1 | ray 0 low, ray 1 equal to 1−q, Y low digits both complemented |
| 2 | ray −1 holds A′ = A XOR q, ray −2 holds D = B XOR A |
| 4 | ray −2 holds D′ = D XOR (A′ AND q) |
| 256 | controller has 1−q, ray −1 holds A′, ray −2 holds B XOR (A AND q) |
| 258 | ray −2 holds D′, now the high operand of the next command |

Thus the ordinary raw pair A+2B gains q modulo 4. The staggered
pair A+2D is its negative modulo 4 and loses q. The low write A′
at tick 2 and high write D′ at tick 4 supply exactly the next signed
pair. The test lasts one tick. Its successor lasts 255 ticks.

The inner arithmetic uses a [two-tick gate](../../../Rule30/DoubleRelayJoint.lean).
With A at ray 0, B at −1 and a 1 at ray 1, the change in B equals
A AND (ray 2 OR ray 3). Here that enable equals q. Reversing only A′
after tick 2 changes D′ exactly when q is high.

The gate also works at both alignments of the
[restored-X odometer](../orbit/README.md). At every visited tap
the two physical responses are q AND (m even) and q XOR (m odd),
with m the visit number and q the incoming pulse after its fixed
alignment correction. [Joint.reuse and Joint.persistent](../../../Rule30/DoubleRelayJointVisit.lean)
prove consumption of a previous signed write and sensitivity to a
single edit across all later visits. The 20-cell controller above
is a separate, smaller installation.

## Reading Y from taps

[The canonical seed](../../../Rule30/DoubleRelayJointClock.lean) starts with
the twenty-cell profile at q = 0, blank elsewhere, then takes
512Y + 256X moving ticks during initialization. This has finite
support from −1024Y−512X to 19. A command returns the entire row
to the canonical seed for X′ = 1−X and Y′ = Y+X.

For each i, compare the stock to its moving image after 512·2ⁱ
ticks. The first changed ray scanning west from −1 gives tap i.
The first ten distances are 1, 2, 4, 10, 11, 13, 15, 17, 19, 23.
[Machine.taps](../../../Rule30/DoubleRelayJointResult.lean) proves that the
two physical arithmetic sites are exactly the first two taps.

At an instruction date the current PC and controller determine one
of four fixed observation delays, 0, 1, 256 or 257. The same
tap positions work for every delay and both inputs. The first w
samples recover Y modulo 2ʷ by the
[unitriangular decoder](../../../Rule30/Odometer.lean). There is no elapsed
count parameter in this observation. The theorem holds for every w.

## Independent inputs and interventions

[The independent seed](../../../Rule30/DoubleRelayJointMarker.lean) puts the
same controller on rays 0 through 19, the two raw bits of Y on
−1 and −2, and a single 1 at −4096⌊Y/4⌋−3. Every other site is
zero. Changing only X flips only ray 3 for every Y.

The westernmost 1 moves two rays west per tick. At an instruction
boundary, divide its distance by 512 and take the floor n. Recover
the opening q from ray 3 at a test, or the complement of ray 1
between tests. The base b is ⌊n/2⌋, plus one exactly when n is odd
and q = 0. A whole command takes b to b+q. Y is the unique integer
in [b,b+3] with the observed raw residue modulo 4. At the intermediate
date undo the complement of both raw cells first. The
[finite observer](../../../Rule30/DoubleRelayJointRead.lean) needs only an
upper bound on the support. This is a positional high register,
with two live arithmetic digits.

[Machine.causal](../../../Rule30/DoubleRelayJointResult.lean) gives three
one-site alternatives at every T = 512i. The original Y there is
the input plus i. Let u and v be its raw low and high bits.

| Flip tick | Physical site | Effect |
|---:|---:|---|
| T | T+3 | Opposite control with the same Y |
| T+2 | T+1 | Replace the signed low write, equivalent to changing both u and v |
| T+4 | T+2 | Replace the signed high write, equivalent to changing v alone |

For either data edit, use the unique alternative balance in the
same four-value interval. From T+256 every future source state
agrees with the alternative computation. Its Y differs from the
unedited Y at every instruction boundary. The proof compares the
actual changed cells and the full eastern half of the evolved rows
in [Machine.Installed.cut](../../../Rule30/DoubleRelayJointEdit.lean).
The single-site experiments establish causality. The ordinary orbit
requires no edits.

The control loop has bounded X, changes direction on a fixed schedule
and never tests Y for zero. There is no stationary halting detector
for this construction. Extending the device to a second unbounded
tested register and a program-selected control sequence remains open.

## Replay

```sh
lake build Rule30.DoubleRelayJointResult
python3 -m unittest discover -s tests -p test_double_relay_joint.py -v
python3 -m research double_relay_joint 1 7 --steps 10
python3 -m research double_relay_joint 1 7 --steps 10 --width 4
python3 -m research double_relay_joint 1 7 --steps 10 --cycle 1 --edit low
```

The columns give physical tick, PC, X and Y. The default uses the
independent edge layout. A width chooses the canonical layout and
prints Y modulo the corresponding power of two. The diagnostic
edit takes place after any observation at its own tick.
