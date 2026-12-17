# A stationary detector that waits indefinitely

At physical sites −2 through 1 watch for **0011 at every tick**.
The input to the detector is a single raw cell, sampled every eleven
ticks. For any d ≥ 0 let J = 14+13d. The sampled site is J+7.
Its first high at tick 11k gives the first detector hit at

```
11(k+1) + 26(d+1)
```

If the sampled cell stays low, the detector stays silent forever.
[The proof](../../../Rule30/DoubleTapeReceiverMonitor.lean) requires no deadline,
no preparation of future samples and no assumption on future guards.

## Installation and rearming

Fill every site i < J+10 with bit (26+i−J) mod 143 of
`0x85ade5a420fa313a3bdf23c1cdcca43cbe7`. All higher sites are free.
The receiver reuses the left-moving front from
[Compass](../../../Rule30/CompassQueueFlareWave.lean). The new input contract
and physical relay are in [ReceiverContact](../../../Rule30/DoubleTapeReceiverContact.lean).

* On each low sample before the first high, the entire initial
  background below J+10 is restored, including the two sites above
  the sampled bit. Later data may still produce a high.
* The first high puts **111** at J through J+2 eleven ticks later.
  A low instead gives **010**. More generally the lower state
  computes the OR of J+6 and J+7 on the two outer cells.
* The high launches a front whose motion and arrival exclude 0011
  at every earlier tick. This part works for any subsequent upper
  input. After the first hit, later detector values are unrestricted.
* At any failed sample a one-cell intervention on J+7 alone starts
  a report at the same fixed delay. This includes arbitrarily late
  samples on permanently silent runs.

[ReceiverRoute](../../../Rule30/DoubleTapeReceiverRoute.lean) proves that
a first guarded high on J propagates through arbitrarily many lower
receivers. Every 143 sites costs exactly 26 more samples. There may
be any number of failed samples before the launch.

## An autonomous three-bit selector

Place the source at H = J+143m for m ≥ 0. Put ordinary background
below H+2. At H+2 through H+18 put the seventeen bits of
`4 + 8A + 16B + 32C` in low-bit-first order. All higher sites remain
free. The three live inputs A, B and C are at H+5 through H+7.

| Selector B | H at tick 11 | H+1 | H+2 |
|---|---|---|---|
| 0 | C | 1 | C |
| 1 | A | 1 | A |

The selected value reaches J at tick 11(26m+1). For m positive
the raw J+7 cell is low through 26m failed samples, then reads
the selected value at tick 286m. When that value is zero, every
subsequent sample is zero as well. The selector has installed an
independent stationary boundary above the waiting receiver.
[ReceiverSeal](../../../Rule30/DoubleTapeReceiverSeal.lean) proves that this
boundary protects the receiver forever.

Changing only the initial B cell switches which input drives the
detector. For m positive the lower station starts in exactly the
same state on both inputs. [ReceiverLive](../../../Rule30/DoubleTapeReceiverLive.lean)
proves the raw observations, the one-site edit and the all-time
event equivalence on both unedited orbits.

The monitor solves reporting from a recurring raw signal. The
selector is an example source with one decision. General two-counter
dispatch still needs a physical producer whose first high marks an
arbitrarily late halting instruction.

## Verification

All theorem names are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver`.
The main results are `Contact.again`, `Contact.write`, `Contact.exact`,
`Contact.eventually`, `Contact.touch`, `Open.forward`, `Mux.live` and
`install.live`.

```sh
lake build Rule30.DoubleTapeReceiverLive
python3 -B -m unittest discover -s tests -p 'test_double_tape_receiver.py'
python3 -m research double_tape_receiver 3 100
python3 -m research double_tape_receiver 3 100 --flip
```

The first example is permanently silent. In the second the first
high is at tick 858 and the detector first sees 0011 at tick 895.
[The replay](double_tape_receiver.py) checks all detector ticks on a
finite exact cone. Tests cover unrestricted upper samples, every
selector input and a press on the 258th check of a silent run.
