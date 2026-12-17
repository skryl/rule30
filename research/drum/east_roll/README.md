# Two circulating physical bits with a one-cell overwrite

Set only sites +209 and +219 to a and b. One Rule 30 orbit now
shows a, b, a, b and so on forever on a moving pin. All four
pairs use the same western stock. The register has a real
single-cell write port. Left alone, that cell already carries
the bit being recirculated.

| Event in slot j, starting at zero | Tick | Physical site |
| --- | ---: | ---: |
| Read the first bit | 2730 + 6864j | −1261 − 3168j |
| Write port carrying that same bit | 7696 + 6864j | −3047 − 3168j |

Each read restores the entire 20-cell phase-one packet. Its first
bit is the older of two independent pending data bits. The western
commands consume 528 turns of 13 ticks per slot. All cells at
+638 and farther east can be chosen freely at initialization.

## A causal test

Start with the current pair (a,b). The ordinary next pair is (b,a).
In a separate experiment set the port to w at its actual write tick.
The next pair is then **(b,w)**. The very next read is still b.
The read after that is w. All 640 certified storage cells and the
entire unread western tape satisfy the same interface again. The
same test can therefore be applied at any later slot.

The autonomous circuit rotates two bits indefinitely. Supplying
arbitrary new values to the port still requires an intervention.
The construction lacks the physical route from independent earlier
lamps to these ports, an unbounded queue and a stationary halt alarm.

## Proof

The namespace is `Rule30.DrumEast.Roll`.

- [Travel](../../../Rule30/DrumEastRollRide.lean) and
  [rotation](../../../Rule30/DrumEastRollTurn.lean) preserve both distinctions
  and restore all four states in the opposite order.
- [Port](../../../Rule30/DrumEastRollPort.lean) checks both write choices for
  every stored pair, including restoration of the whole register.
- [Infinite tape](../../../Rule30/DrumEastRollLive.lean) gives `Live.next`
  and `Live.write`. The [orbit](../../../Rule30/DrumEastRoll.lean) proves
  `visible`, `periodic` and `memory`. The initial western tail is
  ultimately periodic. The proof does not prescribe its exact period.

## Replay

```sh
make orbit_fast
python -m research drum_east_roll --slots 4
python -m research drum_east_roll --slots 4 --writes 10
python -m unittest discover -s tests -p test_drum_east_roll.py -v
```

The replay prepares the finite prefix of the tape needed for the
requested slots. It checks every command, all 640 storage cells at
each slot boundary, all read packets and every port before any
optional intervention. The ordinary runs make no changes.
