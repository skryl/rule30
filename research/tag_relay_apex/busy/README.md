# A missed 0110 and an autonomous retry

A single recurring Rule 30 command sends a genuine `0110`, misses it,
and catches every subsequent copy. The first and second transmissions
occupy the same four cells. The neighboring gate changes on its own.
An unclocked detector on one fixed column reports at tick **71,285**,
then every 17,294 ticks. It stays silent forever on a live ordinary
cycle and on both draining controls.

The source is the [autonomous Siren example](../siren/README.md).
The compiled input `1000` creates a marked head in flight. That head
writes the first `0110` behind four older zeros. Once those zeros
retire, each group of four pops consumes one flag and appends two.
The new physical register distinguishes the first flag from later
ones. A single periodic exterior supports unbounded execution. No
script schedules a loss or supplies a replacement packet.

## An unedited run

The wire occupies sites −784 through −781 at offset 1,683. Site −785
is the gate. At offset 2,066, sites −877 through −874 show the
forwarded word. The sensor at −884 has its additional high at offset
2,115 when a flag gets through.

| Visit | Start | Phase | Compiled tape at entry | Appended | Gate | Wire | Forwarded |
| ---: | ---: | ---: | --- | --- | --- | --- | --- |
| 0 | 0 | 11 | 1000 | 10000000 | 1 | 0000 | 0000 |
| 1 | 17294 | 1 | 10000000 | 0110 | 1 | 0000 | 0000 |
| 2 | 34588 | 7 | 00000110 | ε | 1 | 0000 | 0000 |
| 3 | 51882 | 9 | 0110 | 01100110 | 1 | 0110 | 0000 |
| 4 | 69176 | 5 | 01100110 | 01100110 | 0 | 0110 | 0110 |
| 5 | 86470 | 5 | 011001100110 | 01100110 | 0 | 0110 | 0110 |

The missed packet reaches the wire at tick 53,565. Its first retry
arrives at tick 70,859. The [Beacon](../beacon/README.md) match
starts six ticks before the added high. The theorem covers every
alignment of both the sparse and dense detectors.

Input `10` circulates forever through phases 2 and 8. Its wire reads
`1000` and `0000` in alternation and its forwarded word stays `0000`.
Input `0` begins at phase 15 and goes to phase 3, the empty control.
All four inputs use the same western material. The four landing keys
are 352397, 523775, 234614 and 5467, followed by thirteen and seven
spins in the two legs of the [Apex return](../overview/README.md).

## Two causal experiments

At tick 53,565, change just the adjacent gate, just the first high
of the data, or both. The gate change leaves all four data cells
untouched. The second change erases the high at site −783.

| Gate at −785 | Data | Forwarded at 53,948 | Sensor at 53,997 |
| --- | --- | --- | --- |
| 1 | 0110 | 0000 | 0 |
| 0 | 0110 | 0110 | 1 |
| 1 | 0010 | 0000 | 0 |
| 0 | 0010 | 0000 | 0 |

The gate experiment proves the complete sensor trace for the next
464 ticks. Its scope ends there. The second experiment instead leaves
the entire miss intact. Nearly one visit later, at tick 68,804, sites
163 and 174 hold the live request for another copy. Clear only site
163. The original row returns at phase 5 and the comparison row
enters the ordinary 2, 8 cycle. The comparison has no detector hit
at any time, including every window spanning the intervention.

## Reproduce

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_busy 1 --scan --test-gate
python3 -m research tag_relay_apex_busy 10 --scan
python3 -m unittest discover -s tests -p test_tag_relay_apex_busy.py -v
lake build Rule30.TagRelayApexBusyRead
```

The executable builds a finite light cone. It runs the physical cells
before checking them against the compiled tag system. The source check
reads heads and whole appendants using pairs of literal taps on the
38-cell return message. The proof provides an infinite periodic tape.

Within `Rule30.TagRelay.Apex.Busy`, the main results are

* [Gate.first and Gate.contact](../../../Rule30/TagRelayApexBusyGate.lean) for
  the local truth table and sensor trace,
* [unedited and detected](../../../Rule30/TagRelayApexBusySource.lean) for
  a physical miss and every later arrival,
* [Retry.veto](../../../Rule30/TagRelayApexBusyRetry.lean) for the live request
  after the miss, and
* [physical and receipt](../../../Rule30/TagRelayApexBusyRead.lean) for a
  common encoding, original marked-source criterion, head and write
  readings, and all-time detection from the previous request.

The implementation distinguishes nine cases. Its phase 5 represents
all later nonempty trains of flags together. The source train grows
without bound, and the physical instance preserves all its heads and
writes without retaining its length. This leaves arbitrary queue
contents and variable-length delays open.
