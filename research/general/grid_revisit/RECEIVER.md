# A computed report updates a raw register

The [three pulses](../../../Rule30/HiddenFollowRefireStation.lean)
come from one finite patch between blank tails. Append five cells on
its west side at sites −549 through −545. In increasing site order the
five bits are H, M, U, 1, 0. The three variable pins can be set
independently without changing any other cell.

| Tick | Site | Ordinary output |
| ---: | ---: | --- |
| 155 | 0 | D = A OR B |
| 375 | 0 | E = D AND C |
| 507 | −42 | H XOR (if M then NOT U else E) |

The target H moves from −549 to −42 on the ray with offset −549.
With M = 0, the computed E controls whether H toggles. With M = 1,
U chooses a hold or an unconditional toggle.

The [receiver proof](../../../Rule30/GridRevisitOdometerReceiver.lean)
uses the same five-cell meter at phase 49. At tick 495 the total
clock phase is 544, exactly 32 beats. The pair on rays −544 and
−543 switches to 00 at tick 504 if E = 0, or stays 11 through
tick 504 if E = 1. Three updates later the receiver produces its
answer at the same site and tick in either case.

[The causal test](../../../Rule30/GridRevisitOdometerStation.lean)
replaces only the tick-155 report in a second run. Forcing either
value d makes the tick-375 report d AND C and substitutes that value
for E in the write to H. Inverting D changes the target exactly when
C = 1 and M = 0. The original orbit uses no replacement. The
tick-375 report by itself has no proven causal role in this write.

~~~sh
lake build Rule30.GridRevisitOdometerStation
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_receiver 1 0 1 0 0 0
python -m research.general.grid_revisit.grid_revisit_receiver 1 0 1 0 0 0 --flip
python -m unittest discover -s tests/python/general -p test_grid_revisit_receiver.py -v
~~~

The [replay](grid_revisit_receiver.py) checks all 64 input settings
and all 64 diagnostics in its tests. This proves fixed-date routing.
Turning the write into a reusable program controller and proving an
all-time halt criterion remain open.

## Same answer through either route

Set U = 0 and add another independent bit J at site −550. Six
initial cells in increasing site order now read J, H, M, 0, 1, 0.
The [routing proof](../../../Rule30/GridRevisitOdometerFork.lean)
establishes both realizations of the update.

| Route M | Site −43 at 507 | Site −42 at 507 | Site −41 at 507 |
| ---: | --- | --- | --- |
| 0 | J XOR H | H XOR E | NOT E |
| 1 | J | NOT H | E |

At tick 508, site −42 holds **NOT (J XOR (H AND NOT E))** on
either route. Changing exactly one initial cell, site −548,
chooses the route. Flipping the tick-507 center in a diagnostic
changes the tick-508 answer precisely when M and E differ.
The center can therefore supply the next update or have its
effect masked by the other input.

~~~sh
lake build Rule30.GridRevisitOdometerFork
python -m research.general.grid_revisit.grid_revisit_fork 1 0 1 0 1 0
python -m research.general.grid_revisit.grid_revisit_fork 1 0 1 0 1 1
python -m unittest discover -s tests/python/general -p test_grid_revisit_fork.py -v
~~~

Those two [ordinary runs](grid_revisit_fork.py) show 100 and 001
at tick 507. Both write 1 at tick 508. Add `--center` to invert the
middle input. The first answer becomes 0 and the second stays 1.
