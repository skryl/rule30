# Reusing a marker field while a counter keeps growing

One 36-cell join between fixed periodic exteriors drives two counters. One grows without bound. Every 96 ticks three contiguous physical cells spell its low three bits. Writing either upper bit of this small counter changes the subsequent increments. The entire larger pulse train, including its terminal marker, stays intact for a proved interval that grows with the age of the run.

The same unedited row also supports **arbitrarily many simultaneous pulse counts**. This statement concerns sparse, related lengths. It does not establish independently programmable unbounded counters or a stationary halt alarm.

## A short replay

From the repository root run

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_toggle
python -m research.general.grid_revisit.grid_revisit_visit_quad_toggle --through 24 --edit 8 6
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit_quad_toggle.py
```

Both runs start on the same row. The AVX runner samples every trit of each reported train when available. The second run changes two cells after sampling visit 8. The row of three bits changes from 000 to 110. On visit 9 the small counter reads 111 while the outer train has nine Q pulses. Both runs continue with exactly the same growing count through visit 24. The test suite also writes each cell separately and checks short runs with the Python reference.

| Visit | Initial tick | Control and marker | Three cells at +31 | Outer train | Three cells with edit |
| --- | --- | --- | --- | --- | --- |
| 7 | 672 | 1, M1 | 111 | Q⁷ M0 | 111 |
| 8 | 768 | 0, M0 | 000 | Q⁸ M0 | 000, then write 110 |
| 9 | 864 | 1, M1 | 001 | Q⁹ M0 | 111 |
| 10 | 960 | 0, M0 | 010 | Q¹⁰ M0 | 000 |
| 24 | 2304 | 0, M0 | 000 | Q²⁴ M0 | 110 |

The two bits are assigned only in diagnostic copies. Subsequent increments take place in ordinary Rule 30. The smaller register persists after the proved separation interval too. At those later times the diagnostic run has no guarantee about the entire large count.

## Physical setup

Ray r at tick t is site `t−r`. A moving cut at ray r reads a trit every tick. A one at ray r−1 yields 2. Otherwise the trit equals the bit at ray r−2. The chronological words are

| Signal | Trit history |
| --- | --- |
| Q | `200212201220` |
| M0 | `20020201222` |
| M1 | `200212200020` |

A train of length i is the full history Qⁱ followed by one specified marker. No assumption about the next trit is needed.

At time zero the eastern half-line starting at site 1 repeats the 20 bits of `0xf8ba8` most significant bit first. Sites −35 through 0 hold `0xf47831463` in that same order. Continuing west from −36, repeat `0100100000`, with each 0 expanded to the 14 bits of `0x3e28` and each 1 to the 20 bits of `0xf8ba8`, least significant bit first. This is the previously verified 152-cell gain word.

Eight Q pulses flip exactly one of the 36 join cells in moving coordinates. Ray 29 therefore toggles with each visit. Its two values select the ordinary marker M0 or M1 at cut 36, even if the western continuation is arbitrary. A one-cell change of this ray at a visit selects the phase of every later marker. At visit j the growing train begins at ray `36+152j` and time `96j`. It has j complete Q pulses before M0. At time `96j+31` the bits on rays 37, 36 and 35, in that order, give j modulo eight.

## Reopening the same gain cells

The active histories at cut 36 over two visits repeat every 192 ticks. With fixed incoming trits, a cell in the moving frame XORs its previous value with a function only of cells to its east. Such a triangular map restores the first w cells after at most `2^w` applications, with `2^w` a guaranteed return time. For a gain region of m blocks choose `w=152m`. This is an upper bound, with no assertion of minimality.

At every `T = 192·2^(152m)·k`, the original first m gain blocks and join are again present. At time `T+96m` the same orbit has both of the following complete histories.

| Ray | Pulse count |
| --- | --- |
| `36+152m` | `m` |
| `36+152J` | `J = m+2·2^(152m)·k` |

For positive k and m these are distinct. The contact at ray 29 at T selects the younger train. Assigning it high removes all m younger pulses, leaving M1. The older train and M0 lie outside the change's light cone through the end of their entire history. Eight ticks into either train a single cell at ray two below the cut reveals its active or inactive state.

For any starting length m define `s₀=m` and `sᵢ₊₁=sᵢ+2·2^(152sᵢ)`. At tick `96sₖ` there are trains of every length `s₀,…,sₖ` at their respective cuts. Each later gap is divisible by all earlier return periods in visit units. This gives the simultaneous trains by induction. They all occur on the original fixed row. Already the guaranteed positive return for one gain block exceeds practical forward simulation. These long-time statements are Lean proofs. The replay demonstrates the ordinary 96-tick mechanism and the separate three-cell write.

## Proof map

All modules use the prefix `GridRevisitVisitQuadPulseBeat`.

| Suffix | Statement |
| --- | --- |
| Toggle | The 36-cell toggle, alternating marker and persistent single-cell write on finite trains |
| Wind, Drive | The periodic eastern extension and arbitrary finite-depth return for an infinite run |
| Charge, Periodic | Recurring conditional recharge under fixed exteriors, with raw active tests |
| Siblings, Tower | Simultaneous older and younger trains and separation under a live one-cell change |
| Triad, TriadSide | The three-cell binary counter, independent high-bit assignments and preservation of the older train for the next 2j increments |

The standard run has no external computation between ticks. Its pulse counts are mathematical descriptions of explicit trit histories. Interpreting those counts or choosing the sparse return dates is external. A universal construction would still need autonomous data-dependent reuse of the stored information.
