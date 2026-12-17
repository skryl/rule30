# Following a single decision through successive Flare contacts

On a [Weft](../weft/README.md) row, one physical bit controls
both the later reading on the exact Bobbin head ray and the
stationary detector. Changing it once reverses both. A second
change farther west restores both, even though the original moving
queue no longer parses at subsequent authentic addresses.

These are controlled experiments on copies of the autonomous row.
With no interventions the [trajectory](../../../Rule30/QueueDialSerialPath.lean)
is exactly the original Rule 30 run.

## One cell per relay

Use N, T, A and D from Weft. For i from 0 through 5N the diagnostic
site and time are

    tick = T + 28 + 156i + 134
    site = A − 78i − 66

Every site is determined by width alone. Each time lies strictly
after the genuine command launch and strictly before its head-ray
crossing. On a match all the sites are visited during the append.

At the start of a relay the circuit carries either the ten-bit
wave 320 or an indefinitely quiet periodic field. After 134 ticks
the single site reads respectively one or zero. From that point
there are [22 more ticks](../../../Rule30/QueueDialSerialRelay.lean)
until the next relay boundary, 78 sites west of the previous one.

| Incoming signal | Leave cell alone | Flip cell |
| --- | --- | --- |
| Wave | Wave | Permanent shield |
| Quiet field | Quiet field | Wave |

The [local certificates](../../../Rule30/QueueDialSerialCell.lean) check
the full regenerated wave and an entire western half-line.
They need no promise about arbitrary cells beyond the prescribed
eastern margin.

## What survives repeated changes

Take any prefix of these opportunities. Choose any subset for
one-bit changes, in sequence on a single diagnostic run. At the
next boundary the signal is the original Bobbin head XOR the
parity of the number of changes.

* All [later crossings](../../../Rule30/QueueDialSerialCross.lean) at
  distances m ≥ 234i+78 after i opportunities read that value.
  This always includes the exact head ray.
* The [stationary column](../../../Rule30/QueueDialSerialAlarm.lean)
  preserves its clock until the decision. A final one produces the
  first pair of zeros ending at D. A final zero preserves the clock
  forever. No other edit-dependent date occurs.
* At least one change leaves a
  [permanent moving discrepancy](../../../Rule30/QueueDialSerialDamage.lean)
  on the first changed ray. Later changes all lie farther west.
  Every subsequent authentic visit from the next command onward
  rejects every prospective tape at its old address.

Thus [two changes](../../../Rule30/QueueDialSerialResult.lean) can restore
both output readings while the calibrated queue remains damaged.
The chain establishes physical transmission and its limits.
The independent copy of the input that feeds the original
comparison remains necessary in this construction. A signal driven
directly by an arbitrary generated head is still open.

## Verification

    lake build Rule30.QueueDialSerialResult
    python3 -m research queue_dial_serial
    python3 -m unittest discover -s tests -p test_queue_dial_serial.py

The shortened AVX-512 replay checks all 64 edit selections for each
of four one-bit input pairs. It samples each pre-edit value and
four later crossings, then checks site 2 through D+55. The tests
also include an eleven-contact example. The proof covers the full
timeline, exact moving rank, all lengths and infinite silence.
