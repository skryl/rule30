# Repeated live zero tests and a three-bit register

A finite nonblank interval launches an arbitrary number of countdown visits. The same 73 cells in moving coordinates receive every visit. A live zero test changes a register digit and generates a second usable marker. The carrier still has a remaining count on every nonterminal visit.

For example, the following three runs use an AVX runner when built.

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_beat 16
python -m research.general.grid_revisit.grid_revisit_visit_quad_beat 16 --at 8 --edit flag
python -m research.general.grid_revisit.grid_revisit_visit_quad_beat 15 --edit low
```

At visit 8 of the first run, the first marker is low, the second high and eight more visits remain. At visit 16 the two markers reverse. In the second run, flipping just the zero flag at visit 8 flips the second marker. In the third run the low digit at exhaustion would be 1. With that digit changed to 0, the gate leaves the middle digit alone. Only the edited runs stop observation after the chosen visit.

## Layout and timing

For input `i`, put `m = ceil(8i/3)`, `n = 16+56m` and `s = 3m−8i`. The rightmost 16 cells are the low marker header. A supply of `m` identical 56-cell blocks provides `3m` copies of the 12-tick pulse Q at cut `n`, ending with marker M0. The next 73 cells are a preimage of `0x777f25a0852fd05b30` under the first `s` pulses. All outer cells are zero. Alignment takes at most 24 ticks.

Let `T = 12s+96j` for `0 ≤ j ≤ i`. Ray `n+r` at tick `t` means ordinary Rule 30 site `t−n−r`.

* At T the cut carries `8(i−j)` remaining pulses and M0. The 73-cell register is in phase `j mod 8`.
* At T+9 the cut at `n+14` carries M0 for a remaining count and M1 for zero. The marker codes are chronological trits `20020201222` and `200212200020`. A trit is the minimum of 2 and the unsigned two-cell value just east of the cut, with the nearer cell as the high bit.
* At T+13 rays `n+12, n+14, n+16` hold the zero flag H, low bit A and middle bit B of the visit operation. Write `j mod 8 = 4C+2B+A`.
* At T+15 rays `n+15, n+16, n+60` hold `A, B XOR (H AND A), C`. The middle digit changes exactly on an odd terminal visit. Forcing either H or A at T+13 gives the corresponding changed formula. These assignments are diagnostic interventions.
* Every eighth visit, including visit 0, the whole plate returns. At T+47 the cut `n+73` has the marker for `NOT H`. Setting just H to z at T+13 emits the marker for `NOT z`. Setting just A to z instead emits the marker for `(NOT H) XOR z`. The entire suffix beyond that cut at T+47 is identical in all three cases for a given visit. The proof permits any suffix at the start of that visit.

The receiver tests an unbounded countdown on one autonomous orbit and transmits the result into the standard marker interface. The second marker has no leading Q pulses. The original count continues at its own cut. No claim is made that the marker restores the main counter or branches back into it, or that a fixed stationary detector sees just the final event. Those are different requirements.

## Proof map

All proofs are in `Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat`, with the 73-cell extension in `Divider`.

| Module suffix after GridRevisitVisitQuadPulseBeat | Main result |
| --- | --- |
| Base module and Run | Three returning receivers with arbitrary continuation, including the first marker and its 96-tick active history |
| Gate and Trace | Two independent editable cells and finite open-boundary transfer checks |
| Output | Opposite marker and exact common suffix under either separate edit |
| Clock | The eight distinct phases and recurrence for arbitrary visit count |
| Pins | Literal three-bit register and conditional middle-bit update |
| Input | Finite loading, both output ports, ordinary site equations and one-cell diagnostics |

The Python replay samples the two markers from actual spacetime cells. It checks the first five distinguishing trits of the first marker when the user requests an edit at that visit, since later trits can change. For the second marker the replay also reads 16 suffix cells. The Lean proof covers the full suffix.
