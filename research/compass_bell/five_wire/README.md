# Signed input literals and a stationary alarm

The [five-state machine](../five/README.md) can be installed with a
stronger restriction on every initial cell. Fix a formula and the number
of input bits. Before the assignment is known, give each cell one of
four instructions.

* Write a fixed zero.
* Write a fixed one.
* Copy one specified input bit.
* Copy the complement of one specified input bit.

A bit may occur many times. Each occurrence needs just its own source
index and polarity. The template for the entire row is independent of
the assignment. This includes the controller, the register and the
periodic backgrounds. No formula or subformula needs to be evaluated
during installation.

`Rule30.CompassBellApertureFiveWire` proves the following in
`Rule30.Watched.Control.Motion.Quint.Space`.

* `literal` classifies every initial cell.
* `diagram` constructs its wire by applying the encoder to zero and
  single-coordinate assignments. `read_template` proves why this works.
* `wired` identifies the installed row with a finite-patch encoding.
  The left background is the fixed wall and the right background is zero.
* `computed` proves the exact first alarm or permanent silence.
  `decided` gives the equivalence for a list of input bits.
* `raw` and `program` allow arbitrary five-state instructions and
  initial states. For two tests, `two` proves that the first alarm
  occurs at 1995931 precisely for the inputs 1 and 0 respectively,
  with permanent silence for the other three assignments.

The detector checks **01 at sites 0 and 1 at every tick**, including
installation and the return from the moving register. It requires no
checkpoint addresses. This is a finite computation with predetermined
instruction count. It supplies no unbounded halt detector.

## The cost of isolation

Let `m` count the instructions in the compiled formula before assignment.
The register travels for

```
T = 216 (21^m − 1)
```

ticks and moves left by `(2T − 480m)/5` sites. All choices of
instructions have that same geometry. If true, the first alarm is at
tick `21T + 91`. If false, there is no alarm. This uses exponentially
more time than the compact installation.

## Why different instructions cannot mix in the initial row

Starting with `t = 0`, insert `d = 8(t/12 + 1)` ordinary crossings
before the next instruction in time order. Here `t` is the elapsed
time before the insertion and is always a multiple of 12. The register
moves through a cycle of eight verified 112-bit words. The five register
words are members of that cycle. Consequently every group of eight
crossings returns every state unchanged, for any higher bits. Then
the next instruction takes 4080 ticks, making the new elapsed time
`21t + 4320`.

At time `t`, the inserted stock occupies `12d` sites between the
register and the remaining controller. Consider a cut at the left end
of that stock. On the right of the cut, the inverse controller needs
only the earlier instructions. This is `nearby`.

To prove the converse, fix the later instructions and vary the earlier
ones. At time `t` both rows agree on and to the left of the cut and
share `12d ≥ 8t + 21` cells of stock on its right. The retrospective
[Twelve guard](../../../Rule30/WatchGuard.lean) fixes both cells at the cut
as one works backward. Left permutivity then fixes the entire half-row
to their left, one cell at a time, back to the initial row. This is
`separate`. Repeating the cut argument leaves at most one test
instruction influencing any initial cell. A Boolean function of a
single bit is always a constant or a signed literal.

## Reproduction

```sh
python3 -m research compass_bell_aperture_five_wire
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_five*.py'
```

The one-test physical replay starts in state 0. B reports at tick
90811 and C enters the silent family. The two-test replay checks
the moving register through tick 95040, omitting the final guard
and return. The sampled initial cone of 132977 cells has 123403
constants, 1422 positive and 1321 negative copies of the first bit,
and 3435 positive and 3396 negative copies of the second bit. The
full two-test stationary outcome follows from `two`.
