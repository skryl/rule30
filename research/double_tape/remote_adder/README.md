# Two independent words, one live sum ray

A single Rule 30 command launches an arbitrary-width full adder. Each
column consumes two fresh literal bits and the carry from the preceding
column. An actual cell on the Y ray becomes the sum bit four ticks after
the Y literal. Flipping this cell, and only this cell, changes the carry
used by the next column in all eight input cases. The remaining operand
literals do not change.

## Ten commands per column

Carry one is packet 2 (byte 26). Carry zero is packet 3 (byte 50).
Only two bits of the following ten 19-bit commands depend on the
operands. Each variable bit is the high bit of its command.

```text
160917  425755  52369 + 262144*(1-X)  140453  140453
426038  145269 + 262144*Y             140453  140453  140453
```

The first five commands are stage 1 from
[four successive debits](../../double_tape_pent/arithmetic/README.md). Their
output retains both X and the incoming carry c as packet label
$4-2c-X$. Thus the first sum $X$ XOR $c$ and the carry into the Y
operation are simultaneously available. The second gate is new.

| X | c | Middle packet | X XOR c | Carry out |
|---|---|---|---|---|
| 0 | 0 | 4 | 0 | 0 |
| 1 | 0 | 3 | 1 | Y |
| 0 | 1 | 2 | 1 | Y |
| 1 | 1 | 1 | 0 | 1 |

Measured from the start of a column, the X literal is active low at
tick 26, site −13. The intermediate XOR is active high at tick 31,
site −8. The Y literal is active high at tick 78, site −37. The final
sum is active high at tick 82, site −33. The next column starts at
tick 130, site −60, with carry and its complement at sites −57 and
−55. There are no routing maps or additional operands between columns.

If X and Y differ, the complement of the next carry equals the physical
sum bit. This equality still holds when the sum cell is flipped.
In particular the actual sum reappears at site −55 after 48 ticks.
If all higher columns also have differing inputs, the sum is the
literal command emitted into the following pass, for either choice
at the sum cell. Its semantic effect is not restricted to a single
observation.

## Whole words and the detector

The least significant column runs first. One pass with n columns
and a preceding blank gap of parameter k takes $3209+11k+730n$ ticks.
Relative to the station layout (initial phase at site −2), the sum at
zero-based index i is at tick $k+148+130i$, site $-65-k-60i$. The
initial phase reads low for carry one. The returning phase is low
exactly on overflow.

The [fixed remote detector](../../../Rule30/DoubleTapeRemoteAlarm.lean)
uses 64 sites and permits arbitrary k and n. The work area is translated
by the duration alone. In Python the initial phase is at `board.station`,
so add `board.station+2` to the relative site above. With duration T,
the potential first hit is at $T+78+820(20+⌊T/4⌋)$. Overflow gives
that first hit. Without overflow the detector never fires. Flipping
sum bit i changes this verdict iff every higher column has differing
X and Y bits. The possible first date stays fixed.

Complementing Y and choosing carry one computes X−Y modulo $2^n$ and
tests X≥Y. Carry zero instead computes X−Y−1 and tests X>Y.

## Verification

```sh
lake build Rule30.DoubleTapeRemoteAdderEdit
python3 -m research double_tape_remote_adder 1 1 --scan
python3 -m research double_tape_remote_adder 1 1 --edit 0 --scan
python3 -m research double_tape_remote_adder 5 3 --subtract
python3 -m unittest discover -s tests -p 'test_double_tape_remote_adder.py'
```

The physical tests use the repository's orbit_fast and preload_fast
executables. For 1+1 at one-bit width the first hit is 827297. Flipping
the sum at tick 148 removes it. Python checks through the arrival date.
Lean proves all-time absence on negative instances.

* [TwoFiveAddWrite](../../../Rule30/TwoFiveAddWrite.lean) certifies the second
  gate with ordinary and altered trajectories. Every incoming packet
  and every literal are covered. The unchanged lower continuation
  follows from the strict light-cone boundary at time four.
* [TwoFiveAdd](../../../Rule30/TwoFiveAdd.lean) and
  [TwoFiveAddWord](../../../Rule30/TwoFiveAddWord.lean) certify the full adder,
  the registers sampled from the raw row and the integer balance.
* [DoubleTapePentAdder](../../../Rule30/DoubleTapePentAdder.lean) and
  [DoubleTapePentAdderEdit](../../../Rule30/DoubleTapePentAdderEdit.lean)
  prove station issue, return, and `Ready.next_command`.
* [DoubleTapeRemoteAdder](../../../Rule30/DoubleTapeRemoteAdder.lean) and
  [DoubleTapeRemoteAdderEdit](../../../Rule30/DoubleTapeRemoteAdderEdit.lean)
  prove the arithmetic, fixed-exterior encoding and the exact detector
  dependency in the namespace
  `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Adder`.

Only a single carry passes from column to column. This result gives
unbounded-width arithmetic and a live route from a sum cell through
a subsequent command. It leaves open the repeated use of both entire
updated registers on one orbit.
