# Five physical bits on a 44-state moving register

One Rule 30 trajectory can recover any chosen five-bit word after
every lap. At lap number `n`, starting with zero, read the five
individual cells at

```
tick    792 n + 3
sites   −264 n + (23, 25, 30, 33, 35)
```

The first site is the low bit. All 32 assignments occur under a common
control. After each lap the same five values recur 264 cells farther
west. No intervention, outside clock input or orbit reset is used.

## Construction

Each of 44 phases occupies a prescribed prefix of 44 to 60 cells of
the packet. A common 24-cell western instruction with low-bit-first
integer 13837619 advances the phase by one in 18 ticks and displaces
the packet six cells west. The new prefix and a supplied western
continuation are guaranteed for every eastern extension beyond the
required input prefix. This allows the same command to be repeated
indefinitely. At offset three the five taps cover the whole set of
five-bit values. A fixed table picks one of the 44 phases for each
value. Some values have more than one phase.

| Parameter | Value |
| --- | ---: |
| Western period | 687 |
| Shared western prefix | 928 cells |
| Input-dependent part | Up to 60 cells |
| Right exterior in the concrete encoding | All zero |
| Ticks per lap | 792 |
| Displacement per lap | −264 |

The western period is explicit. A finite calculation checks the
18-tick rule on a packed strip with a repeated 36-cell window.
Left permutivity extends the agreement to the entire western tail.

## Scope

Five simultaneous output cells vary independently across the 32
inputs. Choosing a five-bit input requires selecting the appropriate
initial packet. The [four-bit stationary register](../holly_apex_socket/README.md)
has a different interface that accepts four independently varied
initial cells. This 44-phase object still needs an input socket,
controlled updates, and a route back to fixed sites. It supplies
bounded moving storage.

## Verification

* [Code](../../../Rule30/HiddenTileHollyFortyFourCode.lean) checks all 44
  transition certificates including six-bit sets of eastern endings.
* [Run](../../../Rule30/HiddenTileHollyFortyFourRun.lean) proves that the
  physical cells recover the data after arbitrarily many laps.
* [West](../../../Rule30/HiddenTileHollyFortyFourWest.lean) proves the explicit
  common periodic exterior and the theorem `West.persistent` for the
  concrete five-bit input encoding.

```sh
make orbit_fast
python -m research hidden_tile_holly_forty_four
python -m unittest discover -s tests -p 'test_hidden_tile_holly_forty_four.py'
```

The replay checks every intermediate packet and every tap. The tests
also regenerate the numerical certificates and check the packed
period witness against the Lean source.
