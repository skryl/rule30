# A generated Track command returns through the active half

[Track](../../../Rule30/DoubleRelayBobbinTrack.lean) uses eight ordinary cyclic tag
appendants. There is a recurrent program for **every length ≥ 2**.
For example take `P = 01` followed by `q` zeros. More generally
`P[1] = 1`, every later odd index is zero and the even indices are free.
Indices start at zero. Write `R = P 0^q`.

## Sweeps and command

Take a tape of length `(4q+3)·2^h` in phase zero. After `h+1` halving
sweeps its length is `2q+2` and the phase is one. The next sweep selects
exactly the original positions `(4i+2)·2^h` for `i = 0,…,q`.
Let those positions contain `b 0^q`. All others are unrestricted for
this computation. The newly generated tape is

* `0^(q+1)` on low. It empties under further sweeps.
* `R` on high. The odd positions of `R` are exactly `1 0^q`.
  It regenerates the full `R` in phase one on every sweep.

The proof [includes all later sweeps](../../../Rule30/CouplerReturnSweep.lean).
Each sweep spans two actual cyclic tag generations. At zero-based
command `J = 20·(2^(h+1)−1)·(4q+3)+9`, the head is `b`.
High writes the complete program as intermediate records, plus
four zeros. Low appends nothing on this command. On the high orbit
this rewrite continues on generated tapes indefinitely.
[The moving simulation](../../../Rule30/CouplerReturnResult.lean) includes every
such rewrite even after the receiver has taken its sample.

## Fixed receiver and scope

The [installer](../../../Rule30/CouplerReturnBoard.lean) takes the raw tape.
The canonical seeds put `b` at index `2·2^h` and zero elsewhere.
The same parameters and clock threshold serve both.
With queue period `B`, initial queue age `E` and `U = 2^(3J+1)`, take
the first strobe `s` above the common lower bound satisfying
`U | E+s` and `B·s = 33D+2`. The [calibration](../../../Rule30/CouplerReturnWindow.lean)
chooses the common threshold using the residues of **both** canonical
ages modulo 33. The installation computes no sweeps, receives no
separate bit and needs no final launch. The calibration is specific
to this pair of residue classes. The resulting geometry itself
encodes the decision via the parity of `(E+s)/U`.

The raw head lamp at rank `3J+1` reads `b` before the rendezvous.
The [receiver](../../../Rule30/CouplerReturnSignal.lean) gets a strictly later
copy of that sample. On low the first pair of successive zeros
at site 2 begins at tick `605D+170`. On high the protected column
stays intact forever. Flipping the arriving bit reverses the report
in a separate diagnostic run. These conclusions extend to
`Aligned` inputs, where the specified positions are correct and
the arithmetic parity agrees with `b`.

This is a scheduled transfer of one predictable decision. The terminal
does not repeatedly poll a live queue or detect unknown-time exhaustion
on arbitrary inputs. See [Fit](../fit/README.md) for a limit of this clock.

## Checks

```sh
lake build Rule30.CouplerReturnResult
python3 -m unittest discover -s tests -p test_coupler_return.py
```

[Python](coupler_return.py) replays the eight appendants and independently
searches the 33 eligible multiples for small instances. The vast Rule 30
times are checked by integer arithmetic and the Lean proofs.
