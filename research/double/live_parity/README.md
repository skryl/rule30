# A growth controller visible at every transfer

[Rule30.DoubleLiveRouteParity](../../../Rule30/DoubleLiveRouteParity.lean) uses
the same stationary 67-cell detector and raw unary data as
[the growing transfers](../live_scale/README.md). Two programs now give
different physical acceptance outcomes. They share a one-bit controller
and start at `(X,Y,q)=(n,0,1)`.

* Each successful pair of debits earns either one or three ordinary
  increment instructions on the other register. Toggle `q` after paying.
* At a positive even transfer, swap the active and receiving registers.
  Growth mode pays three per pair on the next pass when `q=1`. All other
  cases pay one. Apply the same rule to choose the first rate.
* An unmatched last debit followed by a zero takes the accepting exit
  exactly when `q=1`. The empty initial register and all rejecting exits
  enter an endless increment loop.

The physical test for a positive register is
`z[-123] XOR (z[-57] OR NOT z[-121])`. At every zero test the state of
`q` is site 1 after 58 Rule 30 ticks. Every transfer leaves at least
another 70 ticks before the next pass, so the observer can select the
next rate from this bit. At the final odd transfer the very next tick
gives the stop or reject state. The word on sites −64 through 2 occurs
once on acceptance and never on rejection, including all intervening
and subsequent ticks.

## Independent geometry and operand

For capacity `m`, put `S=3^(floor(log2 m)+1)`, with `log2 0=0`,
`M=S*m`, and `N=S*n`. The C train repeats exactly the same two
inclusive and strict unary tests `[j≤N], [j<N]` on each pass.
The B train depends only on capacity and growth mode. For pass `k`
and position `0≤j≤M`, let `x=floor(j/S)` and `r=floor(x/2^k)`.

* B's second bead vetoes every contact except `x = 2^k mod 2^(k+1)`.
* Its first bead on even `r` is `[r mod 4 = 0]`. On odd `r` it is
  `[k=0] XOR [r mod 4 = 3] XOR (growth AND [k odd])`.

These periodic stripes take no value of `n`, no branch history, and no
computed register sequence. The C train allows a contact only at `j=N`.
The veto there leaves exactly one possible pass for a positive input,
namely `k=v₂(n)`. Zero has none. Even replacing every first bead by
arbitrary bits cannot create a hit at another time.

At the start of pass `k` write `n=2^k*d`. The active register is
`3^u*d`, where `u=k` in growth mode and zero otherwise. If `d` is
even, the parity of `3^u*d/2` is that of `d/2`, giving the next rate
bit. For odd `d`, tripling the active value toggles the parity of its
number of complete pairs. This proves the final stripe formula.
The modes give opposite answers on **every input of odd dyadic
valuation**. On `n=2^k` with odd `k`, only growth mode accepts.

| Input at capacity | Unit credit | Growth enabled | Final zero tick | Decision tick |
|---|---|---|---:|---:|
| 2 at 2 | 2 → 1, reject | 2 → 3, accept | 4736 | 4795 |
| 4 at 4 | 4 → 2 → 1, reject | 4 → 6 → 9, reject | 41728 | 41787 |
| 6 at 6 | 6 → 3, accept | 6 → 9, reject | 41600 | 41659 |

## Checks and scope

In `Rule30.Two.Scale.Switch`, `reached` and `arrived` count ordinary
source instructions. `At.observed` and `reload` identify the actual
controller and next instruction at each transfer. `terminal` gives
the exact reached source state, the corresponding row before and after
the zero branch, site 1 and the entire firing set. `Ready.steer` and
`redirected` show that replacing **only site 1** at the final decision
can choose either exit. The fixed word occurs one tick later exactly
when the replacement is high, and never again. `simulation`, `valid`,
`classification` and `opposite` connect the finite input to both
halting statements.

The observer keeps the pass number and uses the geometric stride.
Only the alarm itself is a fixed window on every tick. The western
stripes implement a proved arithmetic identity for this program.
The intervention theorem applies to the final odd transfer. It does
not show that changing an earlier transfer bit updates the later
western data or that arbitrary two-counter programs can be loaded.

```sh
lake build Rule30.DoubleLiveRouteParity
python3 -m research double_live_parity 2 --grow
python3 -m unittest discover -s tests -p 'test_double_live_parity.py'
```
