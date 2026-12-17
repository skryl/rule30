# A computed X branch writes a second register

Two independently supplied binary words share one stationary trit.
The physical return from X selects zero, one or two Y decrements.
On the usual entry, the number of requested Y decrements is exactly
the number of successful X decrements. Every literal bit appears
once in the arithmetic commands. The compiler supplies X, Y and the
entry label. It does not supply either successor or the request count.

Import `Rule30.DoubleTapeThreeTandemSim`. The namespace below is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem`.

## The handoff and the detector

Both sections use the [dual debit](../three_tandem/README.md)
on low-to-high blocks of one to eight digits. Each block takes
14646 ticks, including a silent reporting guard. At the last X
return, read trit 0 if site −2 is low, otherwise read 2 if site 7
is high and 1 if it is low. This is the actual station controlling
the first Y block.

| X on entry 2 | X return | Y enables | Y decrements |
|---|---:|---|---:|
| 0 | 1 | Neither | 0 |
| 1 | 0 | Second | 1 |
| At least 2 | 2 | Both | 2 |

The last Y return of 2 means all requested Y decrements succeeded.
A single final key 0 rotates 2 into the reporting state 0. Its guard
and command together take 9292 ticks. For N blocks total, the only
possible report time is

```text
D = 14646 N + 9292
```

The detector is one contiguous 8082-site word ending at site −1.
`Test.exact_time` proves that the entire trace has exactly one hit at D
when Y ≥ min(X, 2), and none otherwise. Changing just site −2 on the
initial row enters the second X instruction instead. Y must then be
at least one if X is zero and at least two otherwise.

## Readout and conservation

Decode each section's second written word as zero on an underflow
return, and as its sampled binary value on return 2. The resulting
pair is the saturated subtraction

```text
X' = X − min(X, 2)
Y' = Y − min(Y, min(X, 2))
```

A complementary destination is also possible. If M is the Y
modulus and the initial destination means B = M − 1 − Y, then the
complement of the sampled second Y word means B + min(X, 2) modulo M.
When there is room, the alarm fires and X' + B' = X + B exactly.
See `Test.transfer` and `Test.conservation`. These are statements about
the digit observations along one trajectory. They do not assert a
persistent register holding the entire output word at the end.

## Intervention on the first register

Set X = 1 and start at entry 2. Pick any digit of either X write,
in any block. Complement just that site at its write tick and let
Rule 30 continue. In both cases the return changes from 0 to 2 and
the Y request changes from one to two. Every observed Y input digit
is unchanged. **The second written Y word decreases by one modulo
its width for every possible Y.** If Y = 1 this single change also
removes all alarm hits, including on the infinite tail.
See `Bank.one_cell`, `Test.reroute` and `Test.sensitive`. The edit
tests dependence and plays no part in the unmodified computation.

For X = Y = 1 at widths nine and eight, the ordinary Y output is 0
and D is 53230. Flipping any of the 18 X writes gives Y output 255
and silence. At Y = 256 a high X edit changes the sampled second
Y word from 255 to 254 while both computations report.

## Source instructions and fixed tails

`Machine.sim` is a positive-duration `Two.Realizes` for this table.
A nonzero test decrements, and a zero test preserves the register.

| Label | Operation | Nonzero | Zero |
|---|---|---|---|
| First | DEC X | Second | Done |
| Second | DEC X | Third | Fourth |
| Third | DEC Y | Fourth | Sleep |
| Fourth | DEC Y | Done | Sleep |
| Sleep | DEC Y | Sleep | Sleep |
| Done | Halt | | |

Inside a register the first successful decrement advances the
relation to the first written low bit at tick 9060. The second
instruction covers the rest of that pipeline. At the handoff the
actual trit controls the next label. Both final counters in the
relation use the observed words and station returns. The sleeping
exit always has Y = 0 and its self-loop remains silent forever.
There are at most four active instructions before a final exit.

`Bytes.code` counts the false and true bits in a source list, then
translates each natural a into 1 + floor(log₂(a)/8) little-endian
bytes, taking log₂(0) as zero. With N the sum of those two lengths,
the [fixed exterior](../three_report/README.md) uses the same
period-101 west tail and blank east tail with terminal time
T = 14646 N + 17372. The patch has 22 − cut(T) sites, logarithmic in
the register magnitudes. See `Bytes.size`, `Bytes.pin`,
`Machine.correct` and `Machine.alternate`.

```sh
lake build Rule30.DoubleTapeThreeTandemSim
make preload_fast orbit_fast
python3 -m research double_tape_three_transfer
python3 -m unittest discover -s tests -p 'test_double_tape_three_t*.py' -v
```

The initial row still contains a separate fresh Y word. This proves
control transfer between unbounded-width operands and a particular
finite piece of two-counter code. Arbitrary repeated reads and writes
of both evolving registers remain open.
