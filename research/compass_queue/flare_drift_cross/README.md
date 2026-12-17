# Two separated marks decide whether the generated queue drains

Use cyclic appendants **(0, 01)**, starting in phase zero. Write P for 01
and choose three nonnegative lengths r, s, t. Two independent bits a, b
give four inputs at the same width.

```text
P^r 1a P^(2s) Z_b P^t       Z_0 = 1001       Z_1 = 0111
```

**The queue empties exactly when a differs from b.** Put
L = 9r+10s+7t+16. When the bits differ, the first empty command is L.
In Rule 30 the first consecutive zeros at **site 2** end on that command,
at tick 50+572L. On equal inputs the site repeats `01111011111` forever.
The alarm is checked every tick. There is no intervention in these runs.

## One example

Use r = s = t = 1. The [replay](compass_queue_flare_drift_cross.py)
also tests a separate diagnostic. It flips only site 12032 at tick 15.
This is the actual XNOR cell produced by Rule 30.

| a,b | Input | XNOR | First empty command | First 00 | First 00 after flip |
| --- | --- | ---: | ---: | ---: | ---: |
| 00 | 01100101100101 | 1 | never | none | 24,074 |
| 01 | 01100101011101 | 0 | 42 | 24,074 | none |
| 10 | 01110101100101 | 0 | 42 | 24,074 | none |
| 11 | 01110101011101 | 1 | never | none | 24,074 |

```sh
python3 -m research compass_queue_flare_drift_cross 1 01
python3 -m unittest tests.python.compass_queue.test_compass_queue_flare_drift_cross
```

## Why the two bits interact

A sweep takes each symbol from the front once and leaves its generated
symbols at the rear. A P encountered in phase zero writes another P.
In phase one it writes just a zero. Write k = 2s+a+b, using ordinary
integer addition. Here are the first two sweeps.

```text
P^r 1a P^(2s) Z_b P^t
P^r 0 P^k 0 P^(t+1)
P^r 0^k P^(t+1)
```

Both sweeps start and finish in phase zero. On the third sweep the
first r ordinary pairs regenerate at the rear. The k zeros then disappear.
The remainder is P^(t+r+1). Its phase is the parity of k. In phase
zero it repeats forever. In phase one it leaves t+r+1 singleton zeros,
then empties. The last branch uses 3(t+r+1) further commands. On that
branch k=2s+1, and counting all four segments gives L.

[Pass](../../../Rule30/CompassQueueFlareDriftCrossPass.lean) proves prefix
composition and liveness before every endpoint.
[Pairs](../../../Rule30/CompassQueueFlareDriftCrossPairs.lean) and
[Finish](../../../Rule30/CompassQueueFlareDriftCrossFinish.lean) check the
generated words, first empty date and infinite cycle.

## Installation and moving readings

For fixed r,s,t read letter 2r+1 and letter 2r+4s+3, numbered from
zero. These give a and b respectively. Put their complements at
x = 24+286L and x+1 on the [Mill](../flare_mill_gate/README.md)
field. A third high is common to every input. The patch and both
period-143 tails use only the lengths to set the layout. Taking
r=s=t=n gives one uniform encoding on words of length 8n+6.

[Wire](../../../Rule30/CompassQueueFlareDriftCrossWire.lean) proves each operand
can be changed at its own physical site.
[Clock](../../../Rule30/CompassQueueFlareDriftCrossClock.lean) proves the
equivalence, exact date and one-cell reversal. At each command j,
T = 50+572j, the two adjacent sites x+T and x+1+T carry XNOR(a,b)
and the complement of b. [Track](../../../Rule30/CompassQueueFlareDriftCrossTrack.lean)
proves these readings for every j directly from the two original pins.

The separated source operands are brought together during installation.
The gate computes the decision before the tape empties. The layout
aligns its travel with the known length formula on this restricted
family. The two moving bits preserve the input information and the
decision. They do not implement an arbitrary writable tape.
[Tests](../../../tests/python/compass_queue/test_compass_queue_flare_drift_cross.py) compare queue
iteration with ordinary and edited Rule 30 runs.
