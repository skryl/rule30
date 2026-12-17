# Two disturbances delay each other

Use the [single-defect background](../seven_dot/README.md).
At any n ≥ 0, change site 15n+152 from one to zero for a true
input a. Do the same at 15n+182 for b. Every other cell stays fixed
as a and b vary. The detector tests 01 at sites 0 and 1 every tick.

| a | b | First report on the open receiver | First report with scheduled closure |
|---|---|---|---|
| 0 | 0 | Never | Never |
| 1 | 0 | 1771 + 70n | 1771 + 70n |
| 0 | 1 | 1911 + 70n | 1911 + 70n |
| 1 | 1 | 3549 + 70n | Never |

On the open receiver, adding the second defect delays the report
by 1778 ticks. The proof checks the first 507 seven-tick rounds
of the joint disturbance on a finite cone with 3587 positive cells.
At that return the low 38 bits are in the previously verified
19-word family. The same translation theorem handles every n.

## Continuous XOR detector

The second installation keeps the same positive sites. Its left
patch depends only on n. The detector stays armed at all times.

Let r = 1912 + 70n. Work backwards from a left half-line that
alternates one and zero, with one at site 0. Recover r earlier
left rows in succession, prescribing the usual seven-tick clock at
site 0 on each one. The inverse at each site uses its next value
and the two already recovered values to the right. At site 0, put
a temporary zero at site 1 in this calculation. When the clock is
high that bit has no effect. When the clock is low, an actual one
there means the detector has already fired.

The resulting left control reproduces every earlier first alarm
before r. On runs that have stayed quiet until r, it restores the
alternating left half. Site 0 then remains one forever, independently
of the right continuation. Six inverse cells suffice to synchronize
any boundary pair with the alternating tail. Thus the left patch
uses at most 6r cells with a fixed period-two exterior.

The scheduled version is an exact physical XOR with a finite
distance-dependent control. The unrestricted periodic version
measures a nonlinear change in latency and eventually reports on
the double defect as well. The cutoff depends on the placement, so
it does not provide qualification at an unknown launch time.

## Replay and proof

```sh
python3 -m research compass_bell_aperture_seven_socket 0
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_socket.py'
```

Import `Rule30.CompassBellApertureSevenSocket`. In namespace
`Rule30.Watched.Control.Seven.Edge`, see `firstNear`, `firstFar`
and `firstBoth` for the open timings. Theorems `kept` and `muted`
cover arbitrary cutoffs. Theorems `installation`, `outputs` and
`ports` verify the literal layout. Theorems `exclusive` and `wired`
give the two-input XOR on the scheduled receiver.
