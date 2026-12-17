# A fixed station reads a later generated copy

[Source](../../../Rule30/CouplerCopySource.lean) · [Liveness](../../../Rule30/CouplerCopyTape.lean) · [Timing](../../../Rule30/CouplerCopyTime.lean) · [Physical reads](../../../Rule30/CouplerCopyRead.lean) · [One-cell veto](../../../Rule30/CouplerCopyVeto.lean) · [Result](../../../Rule30/CouplerCopyResult.lean)

One live cyclic tag execution regenerates `0110` every four commands.
For every natural number `n`, a Rule 30 installation lets **3n+1 actual
copies** pass before a later regenerated head triggers a stationary
receiver at column zero. A second productive input to the same program,
with the same installation geometry, never produces a marker and never
trips the receiver. Both orbits obey ordinary Rule 30 on fixed periodic
backgrounds throughout.

The limitation is the scheduled contact. The installation selects a
particular command before execution. The active source is independent of
`n` and its first marker always appears at command 15. Both sources remain
nonempty forever. This establishes a wire for recurrent generated symbols
in a restricted family. Arbitrary cyclic tag halting remains open.

## Live execution

The twelve appendants, in order, are

```text
ε   0110  0110  00001000
ε   0110  001   00001000
ε   0110  ε     00001000
```

The active input `000000100000` produces `001` and consumes that relay.
The final relay bit appends the first marker. Every subsequent visit to a
marker cycles through the following tapes.

| Command | Tape | Next operation |
|---|---|---|
| j = 15+4m | 0110 | pop |
| j+1 | 110 | pop, empty appendant |
| j+2 | 10 | pop and append a new 0110 |
| j+3 | 00110 | discard the last bit of the old copy |
| j+4 | 0110 | the new copy reaches the head |

The control adds `1`, then `6+12n` zeros and another `1` to the active
input. At the chosen command `K = 19+12n` it has `1001`, then it renews
`00001000` indefinitely. The proof excludes a marker anywhere on this
tape at **every** command boundary.

## Physical coupling

Both inputs use [the same socket](../../../Rule30/CopperGuardForkSocket.lean).
The program header has 43 raw cells. A strobe lasts `P = 2^27` ticks.
Initial ages are `8323` and `8323+3·2^(K+1)`. Ages at command K are
`47·2^K` and `53·2^K`. The elapsed time therefore agrees exactly.

* At each earlier mark, four ordered physical head reads on that orbit
  give the literal string `0110`. The queue moves according to its
  resident program throughout, including after the contact.
* At `T = P·(47·2^K−8323)`, the two **whole rows differ at exactly one
  cell**. It is the physical head of the selected command. Its low value
  is the first bit of the latest generated copy. The preceding copy
  supplied the one that actually wrote it.
* The station reads its first spatial `01` at `T+72+129·(T+1)` on the
  active run. One tick later column zero first fails to repeat its value
  from thirteen ticks earlier. Both tests remain silent forever on the
  control. The station requires no clock input, source parse or deadline.

As a separate diagnostic, toggling the selected head once excludes
every parse with its previous head value and reproduces the opposite
execution from that moment forward. Even the earlier histories through
column 41 agree. Thus the toggle interchanges the two **complete**
receiver traces. No toggle is used by either simulated execution.

## Checks

```sh
lake build Rule30.CouplerCopyResult
python3 -m research coupler_copy
python3 -m unittest discover -s tests -p 'test_coupler_copy.py'
```

The [independent checks](coupler_copy.py) run cyclic tag steps and compare
their accumulated costs with the binary ages. Native Rule 30 replays
start at representative contacts with short transmission distances,
including separate one-cell interventions. The complete runs are far
longer. Even `n=0` reaches contact at tick 3,306,213,882,200,064.
The unbounded result and full timing rely on the Lean proofs.
