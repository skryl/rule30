# Two sweeps on one moving bit and a stationary clock

[Heddle.signal](../../../Rule30/PentaHeddleCausal.lean) proves a stationary
Rule 30 alarm for the cyclic tag program `(00,11)` on `(b,!b)^n` for
every positive n. The two rows of each length differ in one cell.
All 4n head readings, including 2n generated bits, occur on the same
uninterrupted orbit. At fixed site 2, monitor for two consecutive
zeros starting at tick zero. This alarm occurs exactly when the
source empties.

There is one independent phase. Every datum on this input family
is either b or its complement, and b already determines the
outcome. The stationary detector operates autonomously. Its
receiver is prepared for a duration chosen from the input length.
The contact schedule below describes measurements and their
source interpretation. It supplies no controls to the orbit.

## Source

Only a high head appends. The phase alternates after every command.

| Input pair | First write | Second sweep on that pair |
| --- | --- | --- |
| 10 | 00 at phase 0 | No write |
| 01 | 11 at phase 1 | Writes 00 then 11 |

After 2n commands the remaining tape is `(!b,!b)^n`.
[The two sweeps](../../../Rule30/PentaHeddleSweep.lean) take exactly 4n
commands to reach either the empty word or `(0011)^n`.
[The cycle proof](../../../Rule30/PentaHeddleLoop.lean) gives first
exhaustion at 4n for b = 1. For b = 0 a block of four commands
deletes and regenerates `0011`, returning the entire configuration.

## Physical contacts

Write d = 24n. Use the [Flare Pin](../../../Rule30/FlarePinMovie.lean)
receiver at A with a launch at J.

```text
A = 32d + 180 + ((54 − 71d − 180) mod 143)
J = A + d
position(t) = J − t
```

[The patch](../../../Rule30/PentaHeddlePatch.lean) has Flare's 143-periodic
western tail through site 12. From J−2d eastward it is blank except
for the four cells `110b` at J−3 through J in order of increasing x.
The remaining western preparation is identical for both inputs.
For t from 0 through d, the physical bit at position(t) is
b XOR (t mod 2). At each earlier tick, the two sites immediately
to its west read `10`, so [one ordinary Rule 30 step](../../../Rule30/PentaHeddleRay.lean)
moves the bit west and inverts it.

For zero-based command k < 4n and write offset j = 0,1 the
measurement ticks are

```text
head(k)   = 6k + (k mod 2)     if k < 2n
          = 6k + 1             otherwise
mask(k,j) = 6k + 2 + 2j
```

[The head theorem](../../../Rule30/PentaHeddleRead.lean) identifies each
measurement with the head of the actual source tape. In input
pair i the high sender k is 2i + (!b). The two writes have future
addresses m = 2n + 2i + j, exactly k plus the current queue length
plus j. At each mask contact the raw bit is b. The written digit
XOR this bit is one, the offset used for that generated head.
The low sender issues nothing. This is an external description of
the phase encoding. The row has no separate record of these masks
or independently editable queued symbols.

At tick d, site A holds b. On b = 0 the site-2 oscillator continues
its period-11 reference trace forever. On b = 1 it first misses a
high and completes its first `00` at d + 2A − 3.
[The all-tick verdict](../../../Rule30/PentaHeddleAlarm.lean) includes
the entire approach to the receiver. Changing only the moving bit
at any tick 0 through d reverses the final alarm. In particular,
[an edit at a first-sweep write contact](../../../Rule30/PentaHeddleCausal.lean)
complements its later generated head. It also complements every
other downstream reading on that shared channel. The final
generated head occurs at tick d−5.

## Replay

```sh
lake build Rule30.PentaHeddlePatch
make orbit_fast
python -m research penta_heddle 4
python -m unittest discover -s tests -p test_penta_heddle.py -v
```

For n = 4 the launch is at 3413 and the last generated head is
at tick 91, site 3322. Only the `10` input completes `00` at
site 2 by tick 6727. Flipping that final head exchanges the two
verdicts. The replay checks the full channel, the receiver aperture,
the tag interpreter and the sensor through the predicted first
break. The proofs give permanent exclusion on the looping branch.
