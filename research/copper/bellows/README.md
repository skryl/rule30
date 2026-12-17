# Stationary reports in every terminal cycle

For the compiled [Mirror](../../../Rule30/DoubleRelayBobbinTrackMirrorCounter.lean)
two-counter program, a stationary listener can use the same four samples at every tick. Use columns −1 and 0.
Compare the pair now with the pair thirteen ticks earlier. A change in
either cell is a positive report.

On the ordinary [Forte](../forte/README.md) Rule 30 orbit the following
statements hold for every pair of input counters.

* If X > Y, the listener stays silent forever.
* If X ≤ Y, the first report is complete at tick 259T+332, inside the
  phase-four write seven commands after the generated phase-five
  choice. T is the contact time. The test needs no access to T.
* A listener starting arbitrarily late still gets a complete report.
  Every interval [N, 2N) with N ≥ 259T+331 contains one.
* Every return to the terminal seed begins a forty-command cycle with
  at least forty disjoint complete reports. Each high in that cycle
  has a lower bound of its own.

| Command offset | Minimum number of disjoint reports inside this command |
|---|---:|
| 0 | 11 |
| 10 | 8 |
| 20 | 12 |
| 34 | 7 |

The two counts use different partitions of time and should not be added.
The bounds on the high commands apply independently within their respective
command intervals.

## Why the report recurs

Suppose the two adjacent columns repeat after thirteen ticks at times
t and t+1. Rule 30 determines the column immediately to their west at
time t from those samples. That column must also repeat. Consequently a
failure at distance k to the west forces a failure at the station between
t and t+k. [This argument](../../../Rule30/CopperBellowsCone.lean) works through
arbitrary intervening cells.

The first westbound packet keeps moving. On link n beyond the listener
the packet [breaks the clock](../../../Rule30/CopperBellowsRelay.lean) at
D+129n+1, where D = 259T+331. The local implication above forces a
complete report at the original pair in the closed interval

```text
[D + 129n + 1, D + 170n + 1].
```

Choosing the first n with D+129n−12 ≥ N puts both samples inside [N, 2N)
whenever N ≥ D. These intervals are used only in the proof. The
[detector](../../../Rule30/CopperBellowsMonitor.lean) continuously compares the
same two sites. Arbitrary observation losses are allowed if complete
doubling intervals remain available arbitrarily late.

## Connection to the interpreter

Once the eight-rule latch returns to its terminal seed, no later tape
can have more than 48 bits. It returns to eight bits within forty commands
and removes at most one bit per command. The phase-four write containing
the first report has a [strictly longer tape](../../../Rule30/CopperBellowsOrder.lean).
Thus every terminal return, including the earliest, comes after reception.

The [exact binary queue ages](../../../Rule30/CopperBellowsSlope.lean) grow by
a factor of 2^40 between consecutive terminal returns. Subtracting the
common initial age and multiplying by the physical clock period preserves
the [lower bounds](../../../Rule30/CopperBellowsInterval.lean) on all these
growth factors. Each complete doubling gives a disjoint report. The
[compiled theorem](../../../Rule30/CopperBellowsResult.lean) is `recurring`.
The existing [moving simulation](../../../Rule30/CopperForteRoute.lean)
identifies each command on these very same orbits.

The sender is still triggered by the first seek decision in one compiled
program. Later reports are forced by the continuing packet. They can also
occur before the first terminal cycle or between high commands, so their
timing cannot identify individual cycle boundaries. Reading a new trigger
directly from each late triple, and handling arbitrary interpreted programs
without a prepared choice, remain open.

```sh
lake build Rule30.CopperBellowsResult
python3 -m unittest discover -s tests -p test_copper_bellows.py -v
python3 -m research copper_bellows
```

The finite checks independently replay short contact rows, downstream
links and literal forty-command latch cycles. They omit the enormous
initial compiled sweep. The infinite claims use the Lean proofs.
