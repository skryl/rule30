# Computing a finite exterior for an infinite five-state program

Import `Rule30.TwoFiveDevicePeriod`. Names are in
`Rule30.Two.Feedback.Five.Device.Stream`.

A program may supply any infinite sequence of positive-cost devices.
The physical input at site −j for j > 0 uses only the first
`ceil(j/19)` devices. The current packet and all earlier arithmetic
outcomes are absent from the compiler. `execute` gives the entire
packet and unread row at every job entry on the same orbit.

For a sequence whose command words repeat after n jobs with period
r > 0, let N and M be the numbers of 13-tick turns through jobs n and
n+r. Then `compile` returns a **computable finite encoding**. It uses
a common periodic western exterior, a variable initial packet and
a blank eastern exterior. `Repeats.run` certifies each execution.
`budget` bounds the patch length plus the western period by

```
19*M + 8 + 2^(26*M).
```

This describes a programmed moving reader. At turn k its packet
occupies eight sites starting at −6k. Its stream of command words is
provided in advance. The packet can vary arbitrarily across returns.

## The spatial search

As in [Pine](../../hidden_tile/pine_stream/README.md), equality of the unread
western tape gives a shifted return. Let R(t,i) be the site i+t of
the row at tick t. For i ≤ −1−19M the return says

```
R(13*M, i) = R(13*N, i + 19*(M−N)).
```

The right side uses only sites strictly east of i. Left permutivity
therefore determines the cell at i from the following 26M sites.
The general [search](../../../Rule30/PacketSpatialSearch.lean) compares these
windows moving west and stops at the first repeated window. A repeat
makes every subsequent cell repeat with the same period. A collision
must occur among the first `2^(26*M)+1` windows.
[Spatial.Determined.encoded](../../../Rule30/PacketSpatialEncode.lean)
turns this into a finite encoding for any family with the same
negative half and a blank east beyond a fixed width.

## Verification

Python uses one packed inverse scan for finite prefixes and the
shifted recurrence for the tail. It can stop after a user-supplied
window budget. The bound can be impractically large for long jobs.

```sh
lake build Rule30.TwoFiveDevicePeriod
python3 -m unittest discover -s tests -p test_two_five_device_stream.py -v
```

```python
from research.two.five_device_stream.two_five_device_stream import exterior
supply = exterior([], [140453], limit=14000, backend="python")
assert (len(supply.patch), len(supply.period)) == (899, 12238)
row = supply.row(4)
```

The constant rotation 140453 gives a 12,238-cell western period.
The tests also cover the command 144107 and a change of command
after the first turn. All five initial packets are checked against
raw Rule 30 evolution.
