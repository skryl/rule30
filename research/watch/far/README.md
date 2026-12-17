# A countdown that transports a computed bit

Rule 30 can count down a row of twelve-cell blocks, carrying a bit over
an arbitrary distance. It can compare the count with a second length
on the left. On equality the bit enters the [NAND
accumulator](../store/README.md), where a program can use it immediately.
The detector watches sites 0 and 1 for 01 at **every** tick.

Run these examples with Python 3.10 or newer.

```sh
python3 -m research watch_far 12 --countdown 155
python3 -m research watch_far 8 9
python3 -m research watch_far 9 8
python3 -m research watch_far 8 8 --gate 6 1 0 --ops '1?0-1?'
python3 -m research watch_far 8 8 --gate 6 1 0 --change 3
```

The first example reports at tick 360. The next two give different
first reports at ticks 300 and 301. The fourth computes XOR, hands 1
to the accumulator at tick 330 and reports at tick 831. The last is a
causality check. With no following instructions the unmodified row
reports at 331. Changing just site 64 at tick 150 gives permanent
silence.

## Autonomous countdown

Use the periodic pattern `000010011111` at sites indexed by their
residue modulo 12 for all sites at or left of 0. Site 1 holds bit 0 of
the finite integer on the right. A block is 1992 written low bit first,
including zeros to width 12. Form the integer `pack(n,x)` by placing
`n` such blocks before **any odd positive** payload `x`. The right tail
is zero.

The left background generates 011 every three ticks until first
report. One crossing `move(x)` is the result of feeding ten such
triples into `pack(1,x)`. From `pack(k+n,x)`, after exactly `30*n`
ticks the complete right word equals `pack(k,move^n(x))` and the left
background is back in phase. The payload is still odd, so its first 1
separates it from the blocks. Each crossing adds 42 bits to its length.
The report is exactly at tick `30*(k+n)`. The countdown needs no
indication of the finish time in the left background.

At the first crossing take the OR of payload bits 6 and 7. At the
second crossing the low 13 payload bits are 5975 if the OR was zero
and 5439 otherwise. Once in these two classes, the class alternates
on every crossing. Payload bit 3 is the current class bit.

## Comparing lengths and carrying a gate

For a programmable gate, start with the right word
`pack(d+2,load(g,a,b,extra))`. The four-bit opcode gives truth table
entry `q = (g >> (a + 2*b)) & 1`. The fixed layout for each opcode
leaves the two operand cells and all bits from bit 49 up free. On the
left use the compiled [period-155 program](../program/README.md) with an
independent count `r`. All the finite programs in this family have
the same periodic tails with the same phase. No cell changes are made
after launch.

| Condition | First 01 or next state |
| --- | --- |
| `d < r` | First report at `30*d+60` |
| `d > r` | First report at `30*r+61` |
| `d = r` | Accumulator receives `q XOR (d mod 2)` at `30*d+90` |

For equal counts these cells trace the computation in the orbit.

| Tick | Site | Value |
| --- | --- | --- |
| 0 | `33+12*d`, `34+12*d` | operands `a`, `b` |
| 30 | `19+12*d`, `20+12*d` | their two current values have OR `q` |
| `60+30*j`, for `0 ≤ j ≤ d` | `4+12*(d-j)` | `q XOR (j mod 2)` |
| `30*d+90` | 2 | received bit |

Each subsequent instruction takes 100 ticks if it continues.
Characters `0` and `1` supply NAND inputs. The input appears at site
−5 at the same time as the accumulator appears at site 2. Character
`-` clears and `?` exits on 1. A final test follows the program.
A taken test gives the first report one tick into the test. If no
test succeeds, the orbit stays silent forever.

With empty program and equal counts, `--change j` for `0 ≤ j < d`
compares against a second evolution in which just the indicated
carried cell was toggled. The two outcomes are always opposite,
including when both the elapsed time and distance yet to go are
arbitrarily large. This comparison is separate from the ordinary run.

## Verification and limits

[watch_far.py](watch_far.py) evolves the whole relevant space-time
cone by the local rule and compares each tick with the boundary
calculation. Import `Rule30.WatchFarCode` for the proofs. Names below
are relative to `Rule30.Watched.Control.Twelve`.

* [WatchTwelve](../../../Rule30/WatchTwelve.lean) and
  [WatchTransport](../../../Rule30/WatchTransport.lean) give the background
  and block identity.
  [WatchUnroll](../../../Rule30/WatchUnroll.lean) and
  [WatchTransit](../../../Rule30/WatchTransit.lean) prove `consume`, `transport`,
  `grows` and `report` for every count and odd payload.
* [WatchCondition](../../../Rule30/WatchCondition.lean) proves `settles` and
  `Tag.flip` with all upper bits arbitrary.
  [WatchCargo](../../../Rule30/WatchCargo.lean) proves `Cargo.delivered` for
  all sixteen gates.
* [WatchUnpack](../../../Rule30/WatchUnpack.lean) and
  [WatchBalance](../../../Rule30/WatchBalance.lean) give the release and length
  comparison. [WatchCompare](../../../Rule30/WatchCompare.lean) proves
  `Cargo.use` and the exact classification `Cargo.schedule`.
* [WatchIntervene](../../../Rule30/WatchIntervene.lean) and
  [WatchFar](../../../Rule30/WatchFar.lean) prove `Cargo.localGate` and
  `Cargo.decisive`. [WatchFarCode](../../../Rule30/WatchFarCode.lean) gives
  the two fixed-tail encodings.

The number of crossings can be arbitrarily large across inputs, but
the initial right word fixes a finite count. The release reads one
result and the continuation has a finite instruction list. This
does not give an unbounded sequence of programmed transfers on one
orbit or establish Turing universality.
