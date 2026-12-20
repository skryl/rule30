# Two dependent Track displays and an all-zero detector

Supply any selected word w and any **even-length** binary payload P.
Each zero emits a zero. Each one emits P. A second pass keeps the
alternating letters selected by the Track cursor, even when the
choice for one block depends on many earlier blocks.

[Plate.result](../../../Rule30/LampStopPlateStream.lean) proves both raw
X tapes and their phase bits on a single Rule 30 run. A stationary
detector also fires iff w contains no ones. That status alone says
nothing about arbitrary program halting.

* A block has 4(|P|+1)+9 commands for either input value. Its contents
  depend only on that value, the fixed payload and the index parity.
* The register initially occupies state 2. It remains there until the
  first one. Index parity then gives the scanning phase. After that,
  zeros toggle it and ones leave it unchanged. The encoder never
  calculates this running phase.
* A pair of possible slots per letter holds X0, X1 or all zeros.
  The first display reads a site at packet age nine. The same site was
  low at ages six, seven and eight. Depending only on static parity,
  the second read is at age 35 or 62. Changing the fresh site alone
  changes the second read iff that slot is selected. This local test
  need not preserve later packets.
* The phase and both complete tapes are observations using fixed
  schedules and deletion of empty slots. They are independent of
  the local alarm test on sites −6 through 1.

For m = (4(|P|+1)+9)|w| + 4, site 23 is low twice, then reports the
presence of a one at tick 216m − 22. On a separate path, changing
just this generated bit reverses every later alarm decision. The
first possible match is at 216m + 21, then exactly every 17 ticks.
The opposite branch stays quiet forever. A similar control is present
after **every** all-zero prefix. Setting it to live blocks the train
through any suffix, even an arbitrarily long string of further zeros.

[The local slot test](../../../Rule30/LampStopPlateTap.lean),
[the terminal control](../../../Rule30/LampStopPlatePilotPulse.lean)
and [the early comparison](../../../Rule30/LampStopPlatePilotStatus.lean)
are separate results. The physical run requires no changes to cells.

```sh
python -m research.general.lamp_stop.plate 01 001 --marks
python -m research.general.lamp_stop.plate 0101 000 --early 1
python -m unittest discover -s tests/python/general -p test_lamp_stop_plate.py
```

The first example displays 0001 and then 00. At site 23 the observed
bits are 001. The actual run has no hits, and the terminal comparison
gives 14493, 14510, 14527, … . In the second example the unmodified
run has hits at 19677, 19694, 19711, … . The early comparison removes
every hit.

The [one-packet mask detector](MASK.md) allows arbitrary fixed addresses,
arbitrary P and either polarity. Its leading raw X mark directly
controls the physical trit. That version displays the substitution only.
The [Shuttle](SHUTTLE.md) construction proves actual exhaustion on a
restricted source. Neither construction proves an unbounded sequence
of general Track passes without reloading the word.
