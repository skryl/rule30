# Four high samples on the eight-phase Queue clock

Report on the fourth of four consecutive **high** Walker samples if
the three elapsed gaps, measured in ordinary Rule 30 ticks modulo 35,
are **(32 or 17), 3, 32**. Ignore low samples entirely. There is no
upper bound on the gap between successive highs. The same test works
at any fixed delivery delay and from any time origin.

[Lean proves the equivalence](../../../Rule30/TrackChimeHalt.lean) with halting
for both eight-phase compilers and both fixed interpreters. The
measured bits are actual Rule 30 cells. The [moving reader](../../forward_loom/spur/README.md)
still locates them using a growing address and clock. It has to
process the low commands as well as the highs. Only the input to the
listener is sparse. A physical sender emitting these pulses and an
autonomous receiver on the same orbit remain open.

## Why four highs suffice

Between consecutive high commands there are 6 to 12 low commands.
Let p be the phase of one high, d the number of commands to the next
high, and v its appendant. Encode v as B using digits 4 and 6 in base 8,
first digit least significant. The panel tick scale for any nonempty
payload P is [exactly](../../../Rule30/TrackChimeMeter.lean)

    S = 2^(192 · length(P) + 92) ≡ 11 modulo 35.

The [time gap](../../../Rule30/TrackChimeGap.lean) between the two actual reads,
in panel units, satisfies

    Δ/S ≡ 8^p · (22 + 24 · (8 + … + 8^(d−1))) + B(v)   modulo 35.

Every appended word and the initial tape have length divisible by four.
Thus the weight on the append term is one since 8⁴ ≡ 1. The word for
phase five can be arbitrarily long. Its residue must stay the same at
each appearance of that phase.

In panel units the required residues are (22 or 27), 13, 22.
[The finite check](../../../Rule30/TrackChimeTable.lean) shows that the
second and third command separations must both be ten. The first
gap rules out a false phase-five interpretation. Hence a match supplies
[three genuine highs](../../double_relay_bobbin_track/three/README.md) ten commands
apart, forcing eventual exhaustion.

Conversely, let H denote the first empty command on a compiled halting
input. The [terminal sweep](../../../Rule30/TrackChimePeak.lean) supplies a high
at either H−40 or H−42, immediately before the three at H−30, H−20,
H−10. The [four times](../../../Rule30/TrackChimeTerminal.lean) have the
required residues. No assumption about traffic after exhaustion enters
this argument.

## An alternative with a free-running clock

Delay each pulse by the same number of ticks

    11 · (1 + B(initial tape)) modulo 35.

On a binary input word this is 11 times one plus the contributions of
27 per zero and 6 per one, with the sum taken inside the parentheses.
The clock can now run continuously. Test for the four absolute phases
**(26 or 6), 23, 26, 23**. A matching quartet implies the gap test.
Every terminal quartet has these phases. The five states for the
[replay](track_chime.py) record zero to three matched pulses or a
permanent report. A low or a silent tick leaves the state unchanged.

## Replay

```sh
lake build Rule30.TrackChimeHalt
python -m research track_chime 00100 00000
python -m research track_chime 00100 000
python -m research track_chime 00100 00100 --commands 1200
python -m unittest discover -s tests -p test_track_chime.py
```

The first replay recognizes commands 160, 170, 180 and 190. The second
recognizes 78, 90, 100 and 110. The third remains quiet on the displayed
prefix. [Anchor](../../../Rule30/TrackSignalAnchor.lean) proves the source recurs.
The replays compute the external sample schedule and cross-check it
against ranks calculated from the full queue. They do not evolve a
physical receiver or establish a Rule 30 universality proof.
