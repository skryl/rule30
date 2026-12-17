# One marked Rule 30 row times every reflection

A two-cell change in a period-26 background gives one moving trigger at
every ordinary tick. A fixed grouping of this row replaces both the moving
mark and the color clock in [Mirror](../mirror/README.md). Every marker cell
follows Rule 30 forever, independently of the input, reflected bits and
computation.

The complete machine remains a hybrid. Each auxiliary site still has
east, previous and west data bits. Static panels test a local word and
enable a copy. The returning signal can OR a high into the computing
row at site −1. The fixed stationary alarm on that row detects termination
in this coupled system. Universality of unmodified Rule 30 remains open.

## A unique moving trigger

Use the [hidden tile](../../../Rule30/HiddenTile.lean) words `0x1ca53f4` and
`0x2ca53f4`, low bits first in increasing site order. Repeat the former
everywhere with a tile beginning at 1, and substitute the latter once on
sites 1 through 26. Only sites 25 and 26 change. In a frame moving east
one site per tick, each tile follows its own 17-phase cycle.

A window of 27 consecutive sites spans two tiles. The 17 words in
[`Roll.tags`](../../../Rule30/PentaMirrorRollWord.lean) occur exactly when the
window starts on the last bit of a blank tile just before a marked one.
The kernel checks both tile labels, 17 phases and 26 offsets. Thus at
time `t` the sole matching window starts at site `t`. With the two-cell
edit removed there is no matching window anywhere, at any time.

## Local grouping

Write `P = 69537`. For every even `D ≥ 2` and positive `N`, the signal
emitted at `send k = P k + 8` must return at `due k = P D (N + k)`.
Put `early k = send k + (k mod 2)`. Install the panel at

    i = (due k − early k) / 2

with its 27 marker cells starting at

    y = (due k + early k) / 2.

Its local gate is open exactly at tick `y`. Even panels copy the current
eastbound bit, odd panels the previous one. The resulting westbound copy
travels `i` sites, reaching the origin at `due k`.

All intervening cells of the trigger orbit are included. Site zero holds
nine, each panel holds 27 and every other positive site holds one to
three. The western half continues ordinarily. Updating any group uses
only its two neighbors and itself. [`Roll.physical`](../../../Rule30/PentaMirrorRollPack.lean)
proves that the grouped transition is exactly one ordinary Rule 30 tick.
Beyond the first panel the widths and panel choices repeat every
`P (D − 1)` sites. The initial grouped row repeats after twice that.

For the fixed universal installation `D = 9922320`, `N = 496116`.
The first panel sits at 171152172893538716. Its first marker cell is
171152172893538724. The grouped tail period is 1379936592606.
These numbers describe a fixed spatial installation, independent of
the program and input.

## Scope and checks

* [`Roll.hits`](../../../Rule30/PentaMirrorRollHit.lean) gives all open gates.
* [`Roll.exact` and `Roll.causal`](../../../Rule30/PentaMirrorRollEcho.lean)
  quantify over every raw trace, all intervening bits and any independent
  preload. Removing the marker changes the returned bit exactly when a
  transmitted high would have arrived over a low preload.
* [`Roll.marker`, `Roll.changed` and `Roll.alarm`](../../../Rule30/PentaMirrorRollBoard.lean)
  close the loop on the fixed universal sender. The alarm tests the
  current plate at every ordinary tick. It ever fires iff the encoded
  machine terminates, equivalently iff it fires arbitrarily late.

Run `python -m research penta_mirror_roll --raw` for a small `D = 2, N = 1`
timing demonstration. The first panel sees only word 97457634 at tick
69541, checked by direct light-cone evolution through tick 69561. The
five requested outputs are 10011 at multiples of 139074. Other panels
use exact tile tables at every candidate tick. Add `--off` to disable
the marker. The replay exercises the line with a synthetic raw input,
while the universal coupling is a theorem.
