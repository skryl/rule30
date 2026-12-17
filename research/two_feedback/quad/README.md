# A two-bit register with a live zero exit

[The one-bit feedback loop](../full/README.md) extends to four
levels in one recurring 102-site packet. `Quad.Station.correct`
proves a `Two.Realizes` result for all natural inputs to this program.
The first exit on DECJZ decrements a positive register.

```
testX    DECJZ X testY checkY
testY    DECJZ Y testX fill1
fill1    INC Y fill2
fill2    INC Y fill3
fill3    INC Y testX
checkY   DECJZ Y sink stop
sink     DECJZ Y sink sink
stop     HALT
```

One pass consumes one X and changes Y by `y → y−1` on positive y,
`0 → 3` on zero. The live register represents a level l from 0 to 3
with `Y = h+l`, using a unary high part h. While h is positive the
allowed levels are 0 and 2. With h empty, all four levels circulate.
Canonical input uses `h=Y` and `l=0`. A separate optional bit starts
l at 2 without changing the left tape, patch length, or detector.

## Physical decisions

In order of increasing level the four packet phases are `6,4,2,0`.
Each pass uses a 19-cell command and 41 equal clock turns. The command
is `107309` when both unary amounts remain, `280326` for X alone,
`2721` for h alone and `384591` at the end. No control symbol is
selected using the live packet during compilation.

| Relative time | Relative site | Value |
| ---: | ---: | --- |
| 0 | −11 | X positive |
| 0 | −1 | h zero |
| 0 | 42 | Low bit of l |
| 0 | 78 | Complement of high bit of l |
| 201 | −20 | Y zero |
| 201 | −13 | Residual high bit |
| 201 | −23 | Next low bit |

The last three entries apply on positive X. After 546 ticks, with
origin shifted 252 sites left, the next high bit is the XOR of sites
−13 and −20 at tick 201. A change to **only the computed Y-zero cell**
therefore inverts the high bit. It leaves the low bit unchanged. The
entire packet and unconsumed left tape return in legal format in all
six cases, for either value of the flag. `Quad.Ready.persistent` proves
the high-bit difference through every remaining active return.

## Fixed detector

`Quad.Station` uses the same 137-bit pattern at −64 through 72 as the
one-bit variant. With `n=max(X,h)+1`, the patch has `72 k + 102` cells
at start `−66 k`, between a period-two left and blank right. Here
`k=42 n+d` and `d=10+56 n` when every suffix passes a finite test on
the negative part of the detector. A conservative fallback takes
`d=10+85720 n`. Program preparation uses neither the initial level nor
a predicted outcome. Every hit is at `13 k+4`.

On canonical inputs `classification` and `changed_iff` give the exact
outcomes. For `Y≤X` they are

| (X−Y) modulo 4 | Ordinary | Any one active Y flag complemented |
| ---: | --- | --- |
| 0 | Hit | Silent |
| 1 | Silent | Silent |
| 2 | Silent | Hit |
| 3 | Silent | Silent |

Both runs stay silent for `Y>X`. The diagnostic change is made once,
at tick `546 i+201` and site `6 k−252 i−20`, for any `0≤i<X`.

```
lake build Rule30.TwoFeedbackQuadSimulation
python -m research two_feedback_quad 6 1
python -m research two_feedback_quad_board 2 0 --edit 1
python -m research two_feedback_quad_search
python -m unittest discover -s tests -p 'test_two_feedback_quad*.py'
```

The moving replay uses the common 12238-site period. The stationary
replay checks the entire detector word at every tick through permanent
pinning. The certificate script regenerates all six active cases,
including both interventions, and eight terminal cases. This is a
fixed decidable loop. The unary high amounts only decrease. General
rewritable unbounded counter arithmetic remains open.
