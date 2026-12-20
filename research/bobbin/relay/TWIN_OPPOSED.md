# A zero test across two ends of the same pulse train

The two counts measure times to the ends of a train of 15-trit periods.
At a cut, the forward count I gives the distance to a future marker.
The rear count J gives the distance to the other marker under inverse scans.
A trit records the incoming carry at a boundary. Its three possible values
are 0, 1 and 2. Trit 2 has its current bit high. The rear period is
`020212121210212`, and its chronological forward order is reversed.

Three different records expose different parts of the problem.

| Record | What ordinary Rule 30 does | What is still needed |
| --- | --- | --- |
| 174 cells | At tick 122, retain I if J is positive or clear it otherwise. Keep J+10 in both cases. | Restore a common rear marker for a second conditional operation. |
| 713 cells | At tick 512, retain I or I−1 if J is positive, otherwise clear I. Run an infinite decrement stream on that result. | Preserve J in a reusable form. |
| 268 cells, repeated | At increasing scheduled dates, transfer one unit of J into 15 units of I until J reaches zero. Produce a raw pair at each step. | Make the last pair select a new operation. |

A fourth demonstration connects the 174-cell update and the countdown on
one orbit using a 534-cell adapter. The inverse schedule is an exact way to find specified cells in one Rule 30
evolution. It uses exponentially large dates. These results leave open
a fixed local alarm, a repeated conditional loop and universality.

## Independent inputs

The raw construction starts from the two-stage reference in
[TWIN_STAGE.md](TWIN_STAGE.md). Use k first records, a transfer and m
second records. At reference tick 13 the counts are

```
I₀ = 132 k + 57 + (159+a) m
J₀ = (22+b) k + 10 + 30 m
```

To move d pulses to the front, prepare the eastern prefix with 15d
inverse sweeps. The two conditional records use two more sweeps so the
test occurs after initialization. This retiming can spread the original
two one-cell pins across many initial cells. The western stock starts
at site zero. Its entire half-line is independent of the operands.

One useful parameterization takes d = 22 k + 10 + 30 r, with 0 ≤ r ≤ m.
It gives J = bk + 30(m−r) and I = 154k + 67 + (159+a)m + 30r.

For a stronger independence check, choose any capacity N first. The
following layout works simultaneously for every 0 ≤ i,j ≤ N.

```
a = b = 0
k = 15 i + 53 (N−j)
m = 11 (N−i) + 44 j
d = 1496 N + 10
I = 10241 N + 67 + 231 i
J = 154 j
```

Here I depends on i alone and J on j alone, once N is fixed. Both
inputs use one common retiming depth for the entire square. These are
large finite initializations. This encoding does not establish that
a fixed finite prefix supports two freely growing counters.

## Conditional update in ordinary time

At site 1 the initial row holds a high. At tick 1, site 2 is high
exactly when J is zero. At tick 2 the 174-cell record has two possible
states. Its two eastern bits agree with that zero flag, and the
remaining 172 bits are identical. The alternative western suffix is
arbitrary and common to the two runs. After 120 further ordinary
ticks that suffix is presented intact at the next cut.

The positive case preserves all I front pulses. In the zero case the
new marker arrives immediately at tick 122. To see the exact count,
sample site t−173 at ticks t = 122 + 15r until the first low. Both
cases leave exactly J+10 complete rear pulses. The positive rear
marker is `222120202`. The zero marker is `0202221200212`. Both have
a high bit at offset 4, where the repeating pulse has a low. This
gives a common scheduled probe of the exact rear count. For a square
of size N the dates are t = 122 + 2^(1474+400000N) − (15r+5) and the
site is again t−173.

The 713-cell variant has a stronger causal test. At tick 2 only site 2
of the whole record and its continuation depends on the zero decision.
A high there preserves I−1 for a=0 or I for a=1. A low clears the
front. In the diagnostic copy a single intervention at that site and
tick changes which result appears on exactly the same input. All
ordinary claims use the unmodified orbit.

The result enters the decrement stream in [TWIN_GUARD.md](TWIN_GUARD.md).
At ticks 515 + 1275r and sites −202 − 541r, the first high occurs at
the result r. This is a moving, scheduled observation. The whole
western initial tail repeats every 908 sites after the first 713.

## Countdown on an unmodified periodic tail

The 268-cell word repeats from site zero. Its normal action adds
twelve periods to the front and two to the rear. The reference cut
then moves three inverse periods. The net counts in round r are

```
Iᵣ = I + 15r
Jᵣ = J − r
```

The same 268-cell record is still waiting at each new cut. Through
round J inclusive, let h = 1474 + 400000N and use

```
t = 2^(h+268r) − (45r+1)
p = t + 1 − 268r
```

At tick t−1 the bit at p−1 is high. At tick t the bits at p and p−1,
in that order, are 01 while Jᵣ is positive and 10 at zero. One tick
later the raw word is aligned again. Its first cell is common to both
outcomes, so a new instruction has yet to capture the difference.
The ordinary sample dates increase strictly between rounds. No
exponential interval is simulated in the replay.

## The joined run

With `mode="bridge"`, the same 174-cell gate now feeds a fixed
534-cell adapter. Every initial row has the same 708 western cells
followed by a 268-bit periodic tail. Let B denote the selected value,
either I or zero.

Two observations are possible on that one row.

- At t = 482 + 180r the complete B returns intact on every round
  without a bound on r. The bit at site −225 − 88r is high exactly
  when the original J was positive.
- At the later inverse reference, the front is B + 24 + 15r. For
  positive J the adapter normalizes the rear marker to `222102210`
  and the countdown reads J + 13 − r. For zero J the new rear has a
  partial period in place of the marker. It stays quiet through
  round 13, with no claim after that point.

For the uniform square, use t = 122 + 2^(h+708+268r) − (45r+1)
and observe site t − 707 − 268r. Through round J + 13 this bit
is high exactly on the last round with J positive. The AVX replay
samples the echo directly and verifies the countdown stock at
tick 122 before evaluating the much later samples by inverse scan.

This particular countdown still requires a scheduled observation.
A [different adapter](TWIN_TWICE.md) supports two conditional
writes with fixed physical coordinates and direct forward samples.

## Reproduction

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twin_opposed -k 2
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twin_opposed.py'
```

The command prints the three gate contacts, the two resulting counts,
the observed rear marker, then the joined echo and countdown. The runner uses
`orbit_fast` with AVX acceleration when available. Inverse sweeps pack
all sampled depths into bit planes. The long test directly reaches
the first alarm at tick 281015 for a retained count of 220.

Key Lean results live under `Rule30/BobbinRelayRailTwinStageRaceOpposed*`.

| Module suffix | Result |
| --- | --- |
| `Source`, `Physical`, `Exterior` | Initializer, control, one-site intervention, raw alarm and common periodic tail |
| `KeepRun`, `KeepRead`, `KeepGrid` | Two-count conditional operation, exact probes and uniform square |
| `DrainRun`, `DrainRead`, `DrainGrid` | Countdown invariant, increasing ordinary dates, raw probes and uniform square |
| `BridgeRun`, `BridgeForward`, `BridgeGrid` | Joint run, indefinite ordinary echoes and scheduled countdown |
