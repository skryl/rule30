# Two-counter input in binary on one fixed script interpreter

The counter representation in
[the script controller](../bobbin_script_deck/README.md) uses
`2^x` physical tokens per bank to hold register value `x`. The loader
starts all three registers at **zero** and builds those tokens during
the computation. Both initial counter values enter as ordinary binary
data in a finite script. The initial program label is a unary field,
followed by the source program from
[the 18-label interpreter](../bobbin_script/README.md).

The same fixed 39-label interpreter and the same eight cyclic-tag
appendants work for all finite two-counter programs, initial labels
and counter values. In `Rule30.DoubleRelayBobbinScriptBoot`,
`Script.Boot.fixed` proves equivalence of halting and
`Script.Boot.moving` gives the moving Rule 30 observation. The bound
below concerns the initial word. Very large intermediate registers
and long run times are still possible.

## Reading a counter

Write the digits most significant first. Each bit `b` is stored as
`1 b`. A single `0` ends the field. Zero has no digit pairs, so the
two counters are always unambiguously separated. The loader follows
the same routine for each bit.

1. Increment the scratch register Z if the bit is high.
2. For every unit consumed from the selected register, increment Z
   twice. The loop stops at the selected register's zero exit.
3. Move Z back to the selected register, one unit per iteration.
   The other input register is untouched throughout.

The resulting register is twice its previous value plus the bit.
Z is zero again. After both fields the unary label is loaded into Z,
and the original interpreter begins seeking that row. On subsequent
rewinds, five skip labels consume the two binary fields and the
initial label without altering the live registers. No external edit
of a register or a script pointer is needed.

`Boot.digit` proves the arithmetic loop, `binary` iterates it,
`load` covers all three input fields, and `rewind` covers every
later restart. `Boot.run` proves that the embedded interpreter
preserves the original halting condition.

## Initial word bound

Let `dx,dy` be the binary lengths of X and Y, with zero length for
zero. For an initial label `k` and a program script of `L` bits,
`Boot.size` gives exactly

```text
13 + 4*(dx+dy) + 2*k + 2*L
```

initial controller cells. The 39 labels use 1,053 controller letters.
Under the eight-appendant compiler, `Boot.inputBound` proves that for
an `m`-label two-counter program the literal cyclic-tag input has at most

```text
515400531968 * (20 + 4*(log2 X + log2 Y) + 4*m² + 12*m)
```

bits. Here `log2` is the integer logarithm with `log2 0 = 0`.
The finite table is large. The bound is logarithmic in the initial
register values and quadratic in program size.

## Packed replay

```sh
python3 -m research double_relay_bobbin_script_boot --x 1 --y 0 --passes 64
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_script_boot.py
```

The replay uses the binary substitution tape and the 39-label table.
It observes the generated register values when a full source script
is available at the interpreter's seek label. On the transfer example
it first sees `(pc,X,Y) = (0,1,0)` after 18 controller rounds and
`(1,0,0)` after 46. A separate test starts with X=2 and Y=1 in the
one-instruction halt program. It checks both loaded registers at
round 48 and observes exhaustion at round 53. The wide-input test
packs a 101-bit X and an 81-bit Y and confirms that the three
physical registers all begin at zero.
