# Recovering a Canal wall across seventeen ticks

The receiver can sit much closer to an upcoming panel. In the
[shared Siren layout](COPPER_GUARD_BATCH.md), the new finite patch has
fewer than `9T` cells where the earlier encoding had more than `40T`.
The new first report takes at most `32T` ticks, less than a quarter of
the original `130T+201`. The moving program and its contact time T are
unchanged. The layout still depends on a chosen opportunity.

## Inverse synchronization

Let a phase-4 Canal half-line extend through site d at time T. When
rewinding one tick, two unknown incoming bits suffice to reconstruct the
earlier row westward. For later bit y and incoming pair (a,b), the
preceding pair is

```text
(y XOR (a OR b), a).
```

For each of 17 successive inverse steps, a short strip erases the
dependence on both incoming bits. All four possible pairs are checked at
every step. The cumulative westward offsets are

```text
8  35  40  47  60  70  75  86  91  108  114  119  126  132  141  149  164
```

The last step already synchronizes at 158. Offset 164 is exactly four
links. Moving four links west and seventeen ticks back changes the
phase by −13, a full period. This proves the following implication
without restrictions on the eastern data.

```text
phase 4 through d at T  ⇒  phase 4 through d−164 at T−17
```

Iteration and the original one-tick bound give the guaranteed cost in
links for a retreat by r ticks.

```text
cost(r)  = 4 floor(r/17) + (r mod 17)
links(T) = 4 floor(T/17) + 17
```

At any earlier t the two histories of **any** compatible panels agree
on every cell through `d−41 cost(T−t)`. Since `links(T) > cost(T−t)`,
the closer station at `d−41 links(T)` has a clean prehistory. Its
ordinary fixed alarm has exactly the original input condition.

## Application to the shared delay family

On the earlier layout the prefix through `31T+9t` is identical in all
runs for `0 ≤ t ≤ T`. The compressed encoding places the closer station
at zero. All paired inputs retain the literal moving queue and its
contact date. The entire half-line through zero has a common clock
history through the new due tick. The alarm uses cells 0 and 1, so it
can distinguish the positive branches on that tick via the eastern
neighbor. The quiet branches remain silent forever.

## Verification

`Rule30.Copper.GuardCompact` contains the inverse strip argument,
`cycle`, `past`, `agree`, `clean`, and a generic finite encoder
for any shared panel geometry. The application theorems include
`moved`, `equalPrefix`, `halt`, `failed`, `uniform`, `quicker`
and `size`.

```sh
lake build Rule30.CopperGuardCompactSize
python3 -m unittest discover -s tests -p 'test_copper_guard_compact.py'
```

The Python check enumerates all possible incoming pairs and cross-checks
the spatial period, reset lengths and finite timing examples. The
all-times bounds use the Lean proof.
