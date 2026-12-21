# Eight-state rotor handoff, December 21

**Verified in Lean.** The `TrackSpoolSpindlePortalShadeLatchRotor`
modules use the namespace `Shade.Latch.Rotor`. `RotorIn` inserts one
additional Boolean after a generated two-bit saturated count. The
eight combinations reach distinct nine-ray words at the same time and
width. The count is 0, 1, 2, or at least 3. `RotorScript.visit`
(theorem `Rotor.visit`) reuses the whole register for every prefix of
an arbitrary preinstalled script. The two instructions restore all
nine cells, consume 3 rays in 2 ticks or 60 rays in 41 ticks, and
leave any prepared continuation intact.

In numerical order the eight words, low bit first along increasing
rays, are encoded by the decimal integers
`93,461,115,476,95,460,113,477`. The first command adds 1 modulo 8.
The second maps the eight indices to `2,5,0,7,6,3,4,1`.
`RotorWall.endless` and `RotorWall.passing` prove that a register
already followed by a period-four `0010` ray wallpaper advances
forever, physically translating one site west every two ticks.
This is a separate hypothesis from the finite scripted source.
The first generated frame in the latter occurs at tick
`203+495m` on ray `281+713m` for m data bits.

**Open.** In ordinary orbit coordinates a reading at tick t on ray
d is the cell at t−d. The moving register and the wall are not a
fixed-site halt alarm. Input projection and finite clipping for the
eight-state script remain to be packaged as for LatchOrbit. Its
last continuation currently uses the infinite inverse of the chosen
terminal suffix. The existing two commands preserve the unordered
partition into even and odd indices. Numerical closure gave 1,152
permutations, without a Lean proof of that cardinality. No growing
addressable memory or universality follows yet.

**Search lead, exploratory only.** `release8x.cpp` is a standalone
beam search, not a certificate. The invocation below uses the older
ordering of the states and writes normalized choices, not raw rays.

```sh
g++ -O3 -march=native release8x.cpp -o /tmp/rotor-search
/tmp/rotor-search 8 0 0 70000 112 93 95 113 115 460 461 476 477
```

To recover a word from the normalized choices, keep the common
chronological trits already consumed. A new raw ray equals the
chosen bit XOR the parity of nonzero trits in that prefix. Pass the
prefix through this ray by emitting 2 on a high ray, otherwise 1
if the incoming trit is 2, else 0. Toggle the ray on each nonzero
input. Append the common trits stripped by the search step. A
matching temporal output need not yet restore the full raw frame.
Appending the normalized choices `001` one or more times often
restores the remaining eastern cells. Check the complete frame
and shared history as in `Rotor.Op.check` before using a result.

The most direct next experiment is a command moving only some
members of one parity class to the other, then checking that it
restores all eight input frames. Another direction is a family of
larger raw frames with a cycle longer than eight. Both need a
compact active wiring argument for independently variable commands.
