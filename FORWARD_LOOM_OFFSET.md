# Independent operands and a length-only sampling time

Import `Rule30.ForwardLoomOffsetHistory` and use
`Rule30.SparseTag.Offset`. A generated, unmarked data bit
selects between equality and a unit offset. The compiler uses
chronological length for all contact parameters, including the
number of previous full generated passes. Each comparison
instruction comes from one raw interior cell.

## Input and result

Write H = U U D D and X = U if b = 1, D if b = 0. Use the
fourteen-bit sparse frames for

    raise(d) (D D X H^m D H^n U E).

The [Lift](FORWARD_LOOM_LIFT.md) substitution expands each
letter a to Q−1 copies of U followed by a, where Q = 2^d.
All three integers d, m and n are arbitrary and nonnegative.
The two runs can be set independently by `separate`.

The stationary 65-bit marker at sites −64 through 0 eventually
appears iff m + b ≠ n+1. This is exactly reachability of the
sparse target by `source`, `result` and `detects`. On the U
branch the alarm tests inequality. On the D branch it tests a
unit offset. A regular language cannot agree with the detector
even on the U branch at any fixed d, by `nonregular`.

## One reference for every chronological length

Let l = m+n, W = 4l+2. Chronological length N = 28 Q (2l+3).
Thus the power of two in N/28 gives Q, and its odd part gives
l. The code uses neither run length separately. Its reference
is the U input with the two run lengths rounded up and down
from l/2. This is the only split at that length for which b
can matter. The strobe z uses the two raw position sums in
[Select](FORWARD_LOOM_SELECT.md) on that reference.

`common` proves common phase calibration, address, age, time,
site and detector schedule for all inputs of a given length.
The earlier boundary pairs in the lower inverse may depend on
the actual input. There is no query of the current tap when
preparing that inverse.

## What reaches the contact

The unspaced generated line appears at command

    j = 2N − 14(W+4).

On every input `physical` exhibits the moving parses of all
d+1 complete generated tapes before the sample. The contact lies
strictly between launches j and j+28 by `lower` and `upper`.
Every marked command is later by `timely`.

The actual site at time t = 2^28 z carries the raw tap at
address 3(j+14)+1. A complete command parse there occurs
exactly when b = 1 and m is n or n+1. It is the unmarked
phase-zero U command j+14. For b = 0 on those two splits,
the sample falls inside command j+8. See `parse`, `unmarked`
and `interval`. For every other split the raw cell can have
either value without changing the alarm.

## Physical comparison and diagnostics

Read only the U slots at raw positions 14Q(i+4)−7 for
0 ≤ i < W, numbering the first raw bit zero. `direct` and
`selected` implement this translation. After four leading true
tests, each U contributes four true tests and each D four false
tests and a turn. Each U contributes a balancing turn at the
end. The selection bit enters through the ordinary orbit.

On the signed register H has effect z ↦ z−2. D reflects the
value by z ↦ −1−z. The timing displacement after the two
operands, in score units, is

    4 (2s−1) (m+s−n−1),

where s is the polarity-corrected physical input. `receives`
gives s = b on both sensitive splits. `history` and `registerAt`
expose the intermediate pulse and signed value at every prefix.

With R = `Duel.budget N`, let r = 2R+4W+4, g = W plus the
possible polarity adjustment, and k = R+2W. The contact site
is 1165+24732r+288g. Define

    T = 1085+80163r+954g+4203k.

On m = n set a = 1−b. On m = n+1 set a = b.
Site 612 at time t+T+612 equals a. The stationary marker
fires exactly at t+T+1224 if a = 1 and never if a = 0.
See `fall`, `rise`, `edge` and `exchangeTime` for the times
and the one-cell flip at site 612.

On all inputs flipping the one contact cell gives the alarm
for the opposite X. A single neighbor flip one tick earlier
also suffices. `noHigh` proves the change at a complete U
launch erases all immediate high-head parses. The external
moving reader certifies the contact. It does not drive the
alarm. `initialized` gives the positive-duration simulation.

`forward_loom_offset.py` computes the strobe and the compact
script. Tests check raw trajectories, signed displacement and
both sensitive splits. The source is decidable. The installer
still selects one finite contact, and the length-only clock
and guard may be enormous. Universality remains open.
