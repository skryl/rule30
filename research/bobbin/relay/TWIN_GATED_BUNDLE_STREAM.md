# A conditional first command on the two-counter stream

The [second zero test](TWIN_GATED_BUNDLE_REREAD.md) can be followed by
the original [five-command Twin program](TWIN.md). The active input to
the first command is the rear register itself.

```text
if rear ≠ 0
    subtract one from front
else
    hold both
read whether the new front is zero
continue with the preloaded two-counter program
```

This operation uses the live rear bit at the entrance to the speed
record. It does not require a branch in the preloaded program or a
change to the row while it runs. Underflow is reported separately.

## Connecting the cuts

Use guard operand one and put the 1,687-ray Twin selector after the
guard. At the reference tick 28 the two possible rear paddings are
16 and 20 pulses. On the tested layouts the selector adds 19 or 15,
respectively. Both now have **35 pulses of padding** and the standard
rear marker. The front has `B + 138` pulses of padding. Thus a
single pair of reference counts suffices on both branches.

The five later commands are `A-`, `A+`, `.`, `B-` and `B+`. In
particular, the rear now accepts ordinary increments and decrements
after its original value controlled a subtraction from the front.

## Finite replay

For the two small inputs use `B = 787` with the same western program
and periodic hold tail. The following are measured pairs from the
[Rule 30 replay](bobbin_relay_rail_twin_gated_bundle_stream.py).

| Stage | Input (1, 0) | Input (1, 1) |
| --- | --- | --- |
| Conditional debit | (1, 0) | (0, 1) |
| B+ | (1, 1) | (0, 2) |
| A+ | (2, 1) | (1, 2) |
| B− | (2, 0) | (1, 1) |
| A− | (1, 0) | (0, 1) |
| Hold | (1, 0) | (0, 1) |

A separate case starts with front 5 and rear 10. It gives `(4,10)`,
`(4,9)`, `(4,8)`, `(3,8)` with subsequent orders `B- B- A-`.
The executable reads the raw cells without interpreting the orders.
It samples the front directly. The rear is measured by inverse scans
on a forward sample of tick 28. It never advances to the exponential
dates of the equivalent rear observations.

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_stream 0 B+ A+ B- A- .
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_stream 1 B+ A+ B- A- .
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_stream
```

The examples establish finite behavior. A full repeated controller
would have to make later commands depend on updated data. The
continuation here is a predetermined stream.
