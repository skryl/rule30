# A stored address chooses what site zero reports

Give the [22-tick controller](../loop/README.md) four independent bits
A, B, X and Y. It computes an address R = A AND B. Eight complete
returns later, R, X and Y are all present in separate cells. The
address determines whether two more returns occur. The same
[continuous station](../../quick_library/steer_signal/README.md) at site zero
reports the selected bit.

| Address R | Full returns | Decision cell | Selected bit | First signal if high, blank suffix |
|---|---:|---|---|---:|
| 0 | 8 | Site 77 at tick 352 | X | 596 |
| 1 | 10 | Site 81 at tick 396 | Y | 666 |

A low selected bit means silence forever. The station checks for
`10?????????0` on its own time trace from tick zero. Each question
mark allows either bit. It receives no address, pass count or
instruction timing. The two exact arrival dates are replay results.
Lean proves the two decision dates, eventual arrival for a high
selected bit and permanent silence for a low one.

## Watch the address travel

| Tick | Sites | Contents |
|---:|---|---|
| 0 | 170, 172, 192, 221 | A, B, X, Y |
| 11 | 179 | NAND(A,B) |
| 88 | 150 | NAND(A,B) at the fourth return |
| 176 | 128, 353, 351 | R, X, Y at the eighth return |
| 198 | 37 through 128 | Controller restored here exactly when R = 1 |

The controller consists of a 30-cell head followed by the same
62-cell frame at every full return. Both shift two sites right.
Every return adds twenty cells to the payload and preserves an
external inverse. The full payload is still recoverable at the last
return. The raw cells at tick 176 require no inverse.

Two **separate diagnostic runs** check consequences of changing a
single cell.

* Flip only site 150 after tick 88. At tick 176 site 128 is reversed
  and sites 353 and 351 still carry X and Y. Eight and ten returns
  exchange roles. The station stays silent in all sixteen cases.
  Forcing this cell changes the control flow without giving a
  reliable instruction for reading the opposite datum.
* Start again and flip only site 128 after tick 176. This reverses
  the ninth reset decision for every input.

Neither intervention occurs in the table of ordinary executions.

## Encoding and proof

Use the original period-137 plate, the head at site 19, the frame at
49 and a zero right background. The literal payload from site 111,
least significant bit first, is

```
0x57ee79af357c02a2191075d7d967c829111632bcdfa39
+ 2^59 A + 2^61 B + 2^81 X + 2^110 Y + 2^420 u.
```

Here u is any natural number. All its bits from site 531 onward are
free. Each 11-tick pass needs at most twelve additional low input bits
to determine an output prefix. At the eighth reset this leaves 228
known payload cells, enough to include both literal candidates.

* [Data](../../../Rule30/MotorRouteData.lean) transports the prefix bounds
  and identifies the stored address and both data cells.
* [Returns](../../../Rule30/MotorRouteReturn.lean) proves the precise
  number of consecutive resets in both the ordinary run and the
  first diagnostic.
* [Readout](../../../Rule30/MotorRouteTable.lean) checks all intermediate passes
  through the decision. The low seven bits are 83 on a turn and
  102 on a permanent escape. A failed reset alone cannot decide this.
* [Physical cells](../../../Rule30/MotorRouteOrbit.lean) proves the site
  coordinates, whole-row restoration and the one-cell experiments.
* [Station](../../../Rule30/MotorRoute.lean) proves the alarm equivalence,
  exact decision cells and recoverability. It excludes false alarms
  even for windows spanning the first diagnostic change.

```sh
lake build Rule30.MotorRoute
make orbit_fast
python3 -m research motor_route --diagnostics
python3 -m unittest discover -s tests -p test_motor_route.py
```

[The replay](motor_route.py) compares the analytical word update with
direct physical evolution. [The tests](../../../tests/python/motor/test_motor_route.py)
include all sixteen inputs, both diagnostics and long suffixes.

This is one data-dependent choice on a growing register. The launch
still specifies two candidate locations. The free suffix is preserved,
but this calculation does not repeatedly address it. A continuing
program needs a representation in which later instructions can make
new choices on the data that earlier operations left behind.
