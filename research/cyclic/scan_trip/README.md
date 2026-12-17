# Two generated cells select early, late or never

Both outputs of a [Twin station](../scan_twin/README.md) control the same
stationary receiver. The bit at J+10 vetoes transmission. The bit at
J+6 selects the earlier arrival. One western tape serves all four inputs,
and the right exterior is arbitrary. The sender operates with no edits.
Both decisions can depend jointly on the original inputs.

## One round on the same tape

The example uses `1201`, the pair update `(!A AND B, A == B)`.
At tick 157 the new first bit is at 5681 and the second is at 5677.
Both answers come from the preceding pair. These readings are on four
ordinary Rule 30 orbits, with the exact same commands and sender.

| Initial | Generated | Packet word | Sites 5598–5600 at tick 321 | First 01 at 0 | First empty, 00100 at −11 | First 00 at −26 |
| --- | --- | ---: | --- | ---: | ---: | ---: |
| 00 | 01 | 78 | 110 | 17,914 | 17,934 | 17,975 |
| 01 | 10 | 26 | 000 | Never | Never | Never |
| 10 | 00 | 178 | 011 | 17,927 | 17,947 | 17,988 |
| 11 | 01 | 78 | 110 | 17,914 | 17,934 | 17,975 |

On input 00 a one-cell change at **5677 on tick 157** delays the
report by 13 ticks. Changing only 5681 instead cancels it forever.
The reverse timing edit on 10 advances the report. Lowering 5681 on
the quiet run enables the late report. The same diagnostic can be
made on either cell of any earlier completed round, retaining all
later instructions and the original history before the edit.

```sh
python3 -m research cyclic_scan_trip 00
python3 -m research cyclic_scan_trip 00 --flip 1 b
python3 -m research cyclic_scan_trip 00 --flip 1 a
python3 -m research cyclic_scan_trip 01 --maps 0231 0231 0231 1201
```

## A generated scan input

The raw [FIFO scan](../scan/README.md) can supply A. In the CLI the first
digit of the pair states the expected scan result and the second digit
supplies B. The loader uses the scan word for the first bit. It checks
the user's expected digit and omits that slot from the western target.
With a one-pair scan, the new A and B arrive at tick 14,510, the pair
update completes at 14,667, and the first empty command is at 472,076
for 00 or 472,089 for 10. The 01 run stays quiet.

```sh
python3 -m research cyclic_scan_trip 00 --scan 0
python3 -m research cyclic_scan_trip 10 --scan 1
python3 -m research cyclic_scan_trip 01 --scan 0
```

The proof allows any scan length and both bits in each scan pair.
The CLI fixes the second bit of every scan pair to zero. It also
checks every station, packet boundary and receiver command in the raw
orbit through the late detector date.

## Physical path

Let q be zero for a raw input pair or the launch tick of the generated
first station. After k complete 157-tick pair operations,

```text
s = q + 157k + 164
n = s mod 34 + 8 floor(s/34) + 8 + 26(extension + 1) + 15
d = 41n
```

The last pair sits at d+105 and d+101. A fixed 148-tick converter
translates the pair into one of three eight-cell packets at d+28.
The next **16-tick command** occupies d+6 through d+27 with value
3645530, little-endian. All three packets have the identical western
boundary sequence `2121130212123030`. This permits a common Canal
background at phase 1 through d and value `0x124b51` on d+1 through
d+21 at tick s. The cells above d+21 now select the outcome.

| Packet | Guaranteed prefix from d+22 | Effect |
| ---: | --- | --- |
| 78 | 9 bits of 163 | First packet at d after 49 ticks |
| 178 | 10 bits of 574 | First packet at d after 62 ticks |
| 26 | 8 bits of 24 | Closed quiet set after 38 ticks |

The free exterior stays unconstrained. For a transmission, the
ordinary `0x0adb` packet crosses n links in 129n ticks. The
[13-tick receiver](../../watch_head_canal/meter_thirteen/README.md) runs
`1 → 11 → 1` on all preceding laps and then `1 → 10 → 0 → ε`.
The first empty command is 20 ticks after the first 01 at zero.
On a veto every lap continues forever. The proof excludes earlier
alarms from tick zero, including scan preparation and all upstream
operations. The Python check of silence has a finite horizon.

## Verification and scope

```sh
lake build Rule30.CyclicScanTripEdit Rule30.CyclicScanTempoAssign
python3 -m research cyclic_scan_trip --lean | diff - Rule30/CyclicScanTripTable.lean
python3 -m unittest discover -s tests -p test_cyclic_scan_trip.py
```

The Lean modules `CyclicScanTrip*` give the three unrestricted-tail
sender certificates and the two live decisions. `Trip.report` covers
arbitrary pairs, `Trip.scan` and `Trip.encoded` cover the scan with
fixed periodic exteriors, and `Trip.adjust` covers single intermediate
edits. `Tempo.Delivery.verdict` includes exact first dates for both
detectors. The signal is endogenous. The number of operations before
the outlet and the two possible finite dates remain fixed by the
installation. This supplies one three-way decision per run and leaves
an unbounded sequence of live stop decisions open.
