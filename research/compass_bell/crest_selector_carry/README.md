# A single launch matters again at every late power of two

Two results concern the [cascade of physical tests](../crest_selector_cascade/README.md).

* An identity for **every** initial row relates a physical bit to
  the joint sensitivity of an answer many tests later. It requires
  no computation by an installer.
* A special diagnostic program makes one initial difference visible
  at arbitrarily many later physical cells of the same two runs.
  Computing this program uses traces of both starting configurations.

Both results use moving observations. Neither is a fixed alarm or a
general cyclic tag simulation.

## Two runs

    python -m research compass_bell_crest_selector_carry 1 0 01 2048

Here w is 1 and the first lookup table is (0,1). The second table
is (0,1). The 4,096 further tests have second entries 0101... .
The diagnostic installer computes the other entries. Both patches
have 8,985 cells. Only initial site 629 differs. All samples are
from direct ordinary Rule 30 orbits.

| Tests completed | Tick | Site | Launch on | Launch off |
|---|---|---|---|---|
| 0 | 564 | 545 | 1 | 0 |
| 1024 | 1588 | −479 | 1 | 0 |
| 2048 | 2612 | −1503 | 0 | 1 |
| 4096 | 4660 | −3551 | 0 | 1 |

The theorem allows any finite list of second entries. Extending
that list preserves every initial command already placed. Each
power of two larger than the initial reading time gives opposite
ordinary bits, up to the number of commands installed. There is no
claim that one finite patch continues to do this forever.

## Joint sensitivity on arbitrary rows

Write H(x,t,j) for site j+t at tick t. Starting with ray j,
make m new tests on rays j−2 through j−2m in steps of two.
For a given time u, XOR the final readings H(x,u,j−2m) over all
subsets of the m initially toggled sites

    j−1, j−3, ..., j−2m+1.

These are exactly the first fields of the m commands. Call the XOR
C(m,u). It is a mixed Boolean difference, equivalently the coefficient
of the product of all m fields in the Boolean polynomial for the
answer. The second fields and the entire upper row stay arbitrary.

For m a power of two and every t,

    C(m,t) XOR C(m,t+m) = 1 XOR H(x,t,j).

When t < m the first term is zero. The **actual generated bit**
therefore decides whether the next m tests have a joint term of
degree m. In particular if the bit is zero, every first field can
change the final answer for some setting of the other first fields.

At two successive powers of two m and 2m, the same identity gives
an exact comparison. Set D to the first reading time of the cascade
and j to the current ray −19−2m. Assume D < m. The joint term of
the next m commands in the answer after 2m tests is

    H(x,D,j) XOR H(x,D+m,j).

The early sample H(x,D,j) is independent of the launch. For the
same initial command slots the joint term differs between two runs
if and only if the actual answer at the preceding checkpoint differs.
These XORs are diagnostics across initial rows. The construction
does not assert an additional physical cell holding each XOR.

## Proof and common program

A change at j−1 remains on that ray. Its effect at j−2 is the
running parity of zeros at j. Taking m differences in the listed
initial slots integrates that zero indicator m times over GF(2).
A temporal difference maps a sequence f to f(t) XOR f(t+1).
It cancels one integration. By repeated squaring, m differences
for m a power of two give f(t) XOR f(t+m). This proves the identity.

To expose actual late bits, use lookup tables (a,1−a) and (0,1)
with a different from the parity of w. The two launches give
opposite initial answers. At stage i form the i-th temporal difference
of the signal on the current ray at the first reading time. The
difference between choosing first entry 0 and 1 at the next command
is this value for i positive, and its complement at i zero. If the
two runs have opposite values, exactly one common choice of the next
first entry keeps them opposite. This works for either specified
second entry. At a power of two beyond D the computed differences
reduce to the ordinary readings XOR an identical early sample.
Hence those ordinary readings differ.

The installer for this diagnostic uses both upper orbits and
successive time traces. It never edits an evolving row. Its ability
to choose a program in this way is separate from the joint
sensitivity identity on arbitrary initial programs.

The eight CompassBellCrestSelectorCarry modules prove the identities,
program construction and physical sample theorem. Replay uses packed
time traces to select commands, then the ordinary orbit tool to read
each bit. Tests also enumerate all toggled subsets for small depths.
