# First common zero of two reloading counters

Import `Rule30.TwoRenewal`. The namespace is `Rule30.Two.Renewal`.

A program with `a+b+4` labels starts with counters `x,y`. Each round
tests and decrements X and Y. If both were zero it halts. Otherwise
a zero X is reloaded by a chain of `a` increments and a zero Y by
a chain of `b` increments. A positive register simply keeps the debit.
`Source.table` gives the ordinary Minsky instructions, `Source.active`
the two register values at every pre-halt boundary and
`Source.first_stop` the exact source instruction count. All four
parameters can be zero.

Let `p=a+1` and `q=b+1`. The independent marks at round `i` are

* `X(i) = (i ≥ x and p divides i-x)`
* `Y(i) = (i ≥ y and q divides i-y)`.

The installer uses `N = max(0,x-a,y-b)+p*q`. It needs neither a
joint simulation nor an arithmetic answer. More generally `periodic`
works for two arbitrary Boolean signals repeating from indices `u,v`
with positive periods `p,q`, using `max(u,v)+p*q` rounds. A first
joint hit later than this prefix would give a prior hit by subtracting
`p*q`. The product term is tight at starts `a,b` for coprime periods.

## Physical observations

| Theorem | Statement |
| --- | --- |
| `support`, `exact_row` | The moving installation changes at most `13365+844*N` sites between a period-12238 left exterior and a blank right exterior. |
| `wires` | Raw X and Y signals arrive at ticks `52*i`, `52*i+26` on sites `-24*i-1`, `-24*i-13` respectively. |
| `report`, `detects` | The 12-cell word 2857, low bit first, at site `-4-floor(6*t/13)` occurs exactly at `52*i+26` for the first joint hit `i`. Every other tick is excluded, including the infinite rotation tail. |
| `fixed_site` | A separate stationary installation makes `Feedback.Five.detector` fire exactly at `13*2049*(4*N+106)+4` if the source halts. |
| `arithmetic`, `number_test` | The halt condition is `gcd(p,q)` dividing `abs(x-y)`. |
| `product`, `coprime` | With starts `a,b`, the moving pulse is at `52*lcm(p,q)-26`. For coprime periods it is at `52*p*q-26`. |
| `coprimality`, `inverse` | With starts `a,0`, the stationary installation accepts exactly coprime periods. The moving pulse gives the least `i≥0` with `p` dividing `i+1` and `q` dividing `i`. |

The five-state packet starts at 4. Each X literal updates the
candidate, then Y either records a sticky success or rearms the
candidate. `result` proves the state after every complete prefix.
Once there is a success the boundary state remains 0 until the
end of the loaded tests. The all-tick marker sees the transition.

## One-cell interventions

`single` and `branch` allow toggling the X wire on a live orbit 26
ticks before that visit's possible marker. `one` and `physical`
cover the Y wire at the marker tick itself, observing after the flip.
The entire remaining observation sequence is that of changing just
that one literal. Arbitrary left or right debris is never replaced.

Allow a reserve of another `p*q` visits. For any initial phases with
a first joint hit, `signals` locates both high wires. `delayX` and
`delayY` show that suppressing either one on this visit postpones
the unique pulse by exactly `52*lcm(p,q)` ticks. This intervention
is an experiment on the running row. It is unnecessary for ordinary
execution, and the reserve size is independent of the result.

For `a=1,b=2,x=1,y=2` the first pulse is at 286. The X intervention
on visit 5 moves it to 598.

```sh
lake build Rule30.TwoRenewal
python3 -m research two_renewal 1 2 1 2 --reserve
python3 -m research two_renewal 1 2 1 2 --reserve --flip 10
python3 -m unittest discover -s tests -p test_two_renewal.py
```

The raw moving-row tests use `preload_fast` for the long inverse scans.
The stationary Python replay uses the shorter delay checked by
`two_five_maps.physical`, so its date can differ from the general Lean
bound. The source, residue criterion and both intervention laws are
unbounded Lean statements.

## Scope

Each clock is prepared independently on a shared control tape, with
a known bound on the first coincidence. The installation does not
recreate a new literal train from the output packet. Reload constants
are fixed by the table. The physical latch chooses the outcome and
time of the first success, but arbitrary register-dependent reloads
and general two-counter halting are still open.
