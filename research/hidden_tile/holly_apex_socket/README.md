# Four independent input cells

The [stationary four-bit register](../holly_apex_bank/README.md)
can now start from four literal Rule 30 cells. Choose the program once.
All sixteen inputs for that program share **every other initial cell**
and can share the two fixed periodic exteriors. No change is made after
the initial row.

| Record, front first | Initial site | Site sampled at tick 5,377 |
| --- | ---: | ---: |
| a | 1,954 | −518 |
| b | 1,955 | −458 |
| c | 1,958 | −361 |
| d | 1,961 | −365 |

A zero encodes Bobbin's X and a one encodes Y. Flipping any one initial
site changes that record alone at the first sample. The five-pop
program then shifts one record and appends the complement of the
departing head every 35,384 ticks. It matches the exact source queue
at every multiple of five pops. Four returns complement each bit and
eight restore the starting value.

## A two-gate test with no edits

Use the nonlinear control instead and put zeros at 1,954 and 1,955.
Let the bits at 1,958 and 1,961 be p and q. After the adapter the
station now returns every 40,708 ticks.

| Tick | −518 | −458 | −361 | −365 |
| ---: | --- | --- | --- | --- |
| 5,377 | 0 | 0 | p | q |
| 46,085 | 0 | p | q | r = NAND(p,q) |
| 86,793 | p | q | r | NAND(q,r) |

The last output uses the first output measured on this very orbit.
The first output also equals the eventual emptiness predicate for
the separate Bobbin pair followed by one zero. This is a Boolean
identity. The nonlinear program has different dynamics from that
pair queue. The hardware has four bits of storage, and an unbounded
queue and a universal halt alarm remain open.

## How the port is wired

1. The 26-cell word starting at 1,954 is the binary representation
   of `16968 + a + 2*b + 16*c + 128*d`, low bit first. It accepts
   any common eastern tail from 1,980 on. A 304-cell western command
   built from 65849 and fifteen 431285 advances produces sixteen
   different Holly Four states at site 1,858 after 208 ticks.
2. A common 4,063-tick moving program reorders these states and
   presents them at site 170. The 443-tick Lift returns the correct
   phase to site zero. Total setup takes 4,714 ticks.
3. The stationary control is already in place. At its offset 663
   the four record bits are again directly visible. No outside
   conversion, lookup or intermediate write occurs on the orbit.

The [capture proof](../../../Rule30/HiddenTileHollyApexSocketCode.lean)
covers all possible eastern continuations beyond the 26 cells.
[Socket](../../../Rule30/HiddenTileHollyApexSocket.lean) proves `pins`,
`unchanged`, `enters`, `shifts` and `computes`.
[SocketPeriod](../../../Rule30/HiddenTileHollyApexSocketPeriod.lean) proves
that periodic exteriors exist for each program. It does not compute
the western period. [SocketRun](../../../Rule30/HiddenTileHollyApexSocketRun.lean)
relates the initial sites to every source block and the measured
NAND chain.

## Replay

```sh
make orbit_fast preload_fast
APEX_SOCKET_FULL=1 python -m unittest discover -s tests -p 'test_hidden_tile_holly_apex_socket.py'
python -m research hidden_tile_holly_apex_socket
```

The tests regenerate the sixteen Lean capture paths and check the
complete initial rows for unintended differences. The long test
evolves 32 exact light cones through the capture, translation and
four subsequent returns. Each replay uses a finite prefix of the
common program sufficient to cover those windows.
