# Drift Switch · one programmed write can arrive on any lap

Fix a width m. A Rule 30 orbit can run the productive pair loop for an arbitrary number of laps before one distant input bit changes the first symbol of a newly written pair. **The write site and the reread site are fixed independently of the delay.** Their separation grows with the queue width.

The timing is programmed at initialization. This experiment adds one controlled operation to the ordinary cyclic tag rules. It does not show that arbitrary queue exhaustion can initiate a halt packet.

## Two ordinary orbits

Use [Drift Scan](../flare_drift_scan/README.md) with its same width-m decoder, timing and physical site-2 alarm. The moving signal enters the grid after n laps, with n positive. Define K = 2n+7m+6.

* **Live** uses the undisturbed background. The tape cycles between (01)ᵐ⁺¹ and 1(01)ᵐ. Every pair is eventually consumed and replaced. The heartbeat continues forever.
* **Sent** changes one initial bit at site 26+286K. The reader sees the same tape up to command 2n. On that command a fresh 11 has arrived where the live orbit writes 01. From that point the ordinary rules (0, 01) give the entire continuation. The first missing high at site 2 and first empty contact coincide at **50+572K**.

This is a timed change to one appendant. The ordinary program appends 01 on a one at phase one. **The single replacement by 11 is an additional input operation.** The [delay proof](../../../Rule30/CompassQueueFlareDriftSwitchDelay.lean) and [result](../../../Rule30/CompassQueueFlareDriftSwitchResult.lean) verify the exception and the ordinary transitions everywhere else.

## Tracking the same generated symbol

At age d from 0 through 2m, sample at tick 35+572(2n+d) and site 10+286(7m+6−d). The complement of that raw bit is the generated symbol. The next full command observation occurs 14 or 15 ticks later. The symbol's queue index is 2m−d.

The [west-side proof](../../../Rule30/CompassQueueFlareDriftSwitchWest.lean) shows the two ordinary orbits are identical **at every earlier tick on the entire half-line up to and including that site**. This contact is the first difference. [Age](../../../Rule30/CompassQueueFlareDriftSwitchAge.lean) proves that the tapes at the following command differ solely at the specified index. The physical signal moves 286 sites west per 572 ticks.

For m = 2 and n = 3 the initial bit lies at site 7462. The ordinary reader uses the same five contacts regardless of which bit is loaded.

| Age | Probe tick | Site | Command tick | Live tape | Sent tape |
| ---: | ---: | ---: | ---: | --- | --- |
| 0 | 3467 | 5730 | 3482 | 010101 | 010111 |
| 1 | 4039 | 5444 | 4053 | 10101 | 10111 |
| 2 | 4611 | 5158 | 4626 | 010101 | 011101 |
| 3 | 5183 | 4872 | 5197 | 10101 | 11101 |
| 4 | 5755 | 4586 | 5770 | 010101 | 110101 |

The marked head is now consumed, appending 0. Eventually the generated 001 reaches the front. The sent run empties at tick 14922. Increasing n by one adds 1144 ticks to all these times and leaves the five probe sites fixed.

## Controlled tests on separate copies

These tests use deliberate external edits. Choose any of the probe ages.

* **Insert** flips the live probe. The full tape and phase from this command through exhaustion match the sent run. Site 2 reports the same first 00.
* **Remove** flips the sent probe. The full decoder sees the live run from this command onward. A stationary shield forms and site 2 stays on the original heartbeat forever.
* **Restore** first flips the live write site and then flips the probe at a later age. The changed symbol is present on the intervening commands. The decoder and clock then agree with the productive run forever. The physical row retains the shield.

[Send](../../../Rule30/CompassQueueFlareDriftSwitchSend.lean), [Lock](../../../Rule30/CompassQueueFlareDriftSwitchLock.lean) and [Return](../../../Rule30/CompassQueueFlareDriftSwitchReturn.lean) prove these outcomes for unbounded widths and delays. The shield stops the external station search. The halt detector itself only watches site 2 for 00.

## Scope of the interpretation

For n = 7r the same initial row is also the ordinary Drift Scan input with width m+2r and its last pair marked. That larger reader sees a preexisting mark. The smaller reader sees a delayed write. The theorem `two_readings` proves both descriptions and the common physical alarm date. Width is external calibration. There is still one moving signal, and its presence and arrival time are set at initialization. The experiment does not supply an arbitrary sequence of independent runtime writes or a universal halt test.

## Reproduce

```sh
make orbit_fast
python -m research compass_queue_flare_drift_switch 2 3
python -m research compass_queue_flare_drift_switch 2 3 --mode live
python -m research compass_queue_flare_drift_switch 2 3 --mode insert --age 4
python -m research compass_queue_flare_drift_switch 2 3 --mode remove --age 4
python -m research compass_queue_flare_drift_switch 2 3 --mode restore --age 4
python -m unittest discover -s tests -p test_compass_queue_flare_drift_switch.py
lake build Rule30.CompassQueueFlareDriftSwitchResult
```
