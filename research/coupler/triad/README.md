# Three inputs, one late voltage

[Flare](../../compass_queue/flare/README.md) · [TrackFront](../../track/front/README.md) ·
[Replay](coupler_triad.py)

Use Flare bit `86+i−a` at every site `i<a`. Everything from site
`a` eastwards is initially arbitrary. At each tick `11k`, until
the first departure, the three sites starting at `a` have the
following effects.

| Word in increasing site order | Site a−1 six ticks later | Outcome |
|---|---:|---|
| 001 | 0 | The entire lower half returns for another test |
| Any of the seven other words | 1 | An irrevocable signal travels west |

Thus the first high at `a−1` on ticks `11k+6` identifies the
successful round. Earlier visits can last indefinitely. The
first different bit of the three is at offset 0, 1 or 2. All
eight continuations of each corresponding four-site front are
committed. Their weights 26, 28 and 30 cancel the position offsets.

Watch any fixed site `i` with `a−i ≥ 15` and `a−i ≡ 7 mod 13`.
The first temporal **010** there ends at

```
11k + 2(a−i) + 4.
```

No high at a qualifying tick means no report. The detector itself
only reads this one column, without any strobe or deadline.

## What comes through the line

Start the same entrance at `b = a + 143n`, with `n > 0`. This
already installs the lower entrance. The first high at the upper
entrance in round `k` is equivalent to the first high at the
lower entrance in round `k + 26n`. In that lower round the actual
three bits are always **000**, even if the upper input was
something else. Sites `a` and `a+1` retain their original
values. Site `a+2` alone is low in place of the original high.

To check causality, flip only that late low high on a diagnostic
copy. The resulting 001 rearms the entrance. This suppresses the
scheduled 010 and all reports in the following ten ticks. The
diagnostic can allow another attempt later.

A concrete three-input switch uses either `100010101010` or
`100010110001` at `b+3` through `b+14`. The sites above this
guard are free. On 001 a closed nine-cell invariant prevents
reports forever. Any other input reaches the lower switch in
round `26n`. This gives arbitrarily many successful waits via
initial travel distance.

With no guard, site 20 as the lower entrance and site zero as the
receiver, a numerical replay of 001 followed by zeros at upper
site 449 waits through 22 upper rounds. It fires on the next test,
reaches the lower input at tick 1,100 and reports at 1,144.
The theorem supports an unknown upper firing time. Producing that
event exactly on a compiled cyclic tag exhaustion remains open.

## Relation to the original contact

At the older phase-47 armed entrance, a low in the pair at
`11k+10, 11k+11` on site `a+3` is equivalent to a single high
on `a−1` at tick `11k+18`, up to and including the first low
pair. This holds for arbitrary eastern data.

## Verification

* [Triad](../../../Rule30/CouplerTriad.lean) checks the local truth table and return.
* [Front](../../../Rule30/CouplerTriadFront.lean) computes the committed weights.
* [Listen](../../../Rule30/CouplerTriadListen.lean) proves exact first timing and silence.
* [Relay](../../../Rule30/CouplerTriadRelay.lean) proves the two-way delay and 000 recovery.
* [Guard](../../../Rule30/CouplerTriadGuard.lean) proves the permanent quiet branch.
* [Switch](../../../Rule30/CouplerTriadSwitch.lean) proves the switch and veto.
* [Armed](../../../Rule30/CouplerTriadArmed.lean) recovers the original paired criterion.

```sh
lake build Rule30.CouplerTriadArmed
python3 -m unittest discover -s tests -p test_coupler_triad.py
```
