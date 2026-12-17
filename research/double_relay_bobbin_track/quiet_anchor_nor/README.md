# A moving NOR chain with physically editable inputs

[Nor](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorNorLive.lean)
feeds the [Wave](../quiet_anchor_wave/README.md)
decision into any finite sequence of Rule 30 gates. Every gate takes
one tick. Two questions have different guarantees.

* **Installed controller.** At every visit the operand and incoming
  signal are two adjacent, independently editable raw sites.
  Editing either or both at that visit leaves the entire remaining
  program in place. The final gate's output controls the stationary
  `01` detector at sites 0 and 1, with a fixed deadline and perpetual
  silence on rejection.
* **Three initial sites.** On a single common initial row, three
  independent single-site inputs give the same gate decisions,
  including the first NOR and any prescribed number of later
  gates. No edits are made during this run. The proof controls
  the moving gates through the requested depth. A change to the
  third initial site can also affect more distant western cells,
  so this case has no stationary guarantee.

## Raw dynamics

Take a word of d control bits C₀ through C₍d−1₎. Let N = 16+4k.
Use the [Fork geometry](../quiet_anchor_fork/README.md)
with the same N, d and launch site J. Choose even d for a finite
patch on the common background. The [source](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorNorSource.lean)
installs the western controller using only the constant two-phase
oscillator, regardless of A, B and the arbitrary finite upper tail.
The data pins are J+N−9 and J+N−2.

At tick N−1 the sites J−1 through J+1 are `1,!B,A`, so at tick N
site J holds Q₀ = !A AND B. At each subsequent gate i the following
equalities hold in the actual orbit.

```text
tick N+i     sites J−i−2 through J−i     1, Cᵢ, Qᵢ
tick N+i+1   site  J−i−1                 Qᵢ₊₁ = !(Cᵢ OR Qᵢ)
```

[Stage.visit](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorNorStage.lean)
proves this through every split of the word. At that instant the
controller is exactly a fresh installation of the unexecuted suffix.
[Rail](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorNorRail.lean)
proves that a single raw flip of Cᵢ changes the current instruction
in this installation, while a flip of Qᵢ changes the incoming bit.
No further site changes. `altered` proves the resulting physical gate
and the detector verdict from that row. In particular an operand 1
forces zero, and a run of operands 0 transmits the incoming signal
with alternating polarity. The construction has one running Boolean
register. The program is finite and does not regenerate itself.

## Third raw initial input

Take N = 4^(m+2) using `level m`. Start with the same installed
row for A=B=C₀=0 and at most m further commands. Toggle exactly
the requested subset of the following three sites at tick zero.

| Site | New input |
| --- | --- |
| J+N−9 | A |
| J+N−2 | B |
| J−N−1 | C₀ |

[Period](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorNorPeriod.lean)
uses [RayPeriod.blank](../../../Rule30/RayPeriod.lean) for the oscillator
with an arbitrary western rail. The first 2m+2 sites of the
compiled input rail equal the desired arrival rail literally.
The first operand is therefore already present at J−N−1.
[Memory](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorNorMemory.lean)
proves that changing that one site has the same local effect as
recompiling the entire rail throughout the relevant cone.
[Live](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorNorLive.lean)
then proves all three pins, the full first gate, and the signal
after every prefix through gate m. In particular a final zero
after the first operand gives C₀ OR (!A AND B).

For m=1 and one further zero the initial sites are 5327, 5334
and 5207. The first gate sees `1,C₀,Q₀` at tick 64, sites
5270 through 5272. Tick 66 at 5270 holds the three-input result.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorNorLive
python3 -m research double_relay_bobbin_track_quiet_anchor_nor
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor_nor.py'
```

The tests check all four-bit programs, both input edits at
individual gates, all eight three-site settings and upper tails.
Python checks the stationary pattern through the deadline plus 64.
The infinite silence assertion for installed controllers is proved
in Lean.
