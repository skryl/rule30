# Stationary receipt of a periodic Fanout tap

[Vane](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorVaneCycles.lean)
connects a [Beacon](../../watch_head/beacon/README.md) high tap to the fixed
`01` detector at sites 0 and 1. One finite input supports any
prescribed number of complete cycles before receipt. An edit at any
individual high-tap visit reverses the eventual stationary verdict.
After receipt the entire unedited input keeps returning on the east.

The launch time is selected in advance. The western controller uses
the lower digits and the geometry. No history of the highest bit
is needed. The proof gives one stationary receipt per installation.
It leaves the repeated stationary dispatch problem open.

## Reading the active word

Write the word as u followed by b. Put m = |u|, h = Counter.tap m.
Choose a launch time N and a cable length d with N+d even. Use
[Fork geometry](../quiet_anchor_fork/README.md)
with launch site J. Let I = J+N.

[Seed](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorVaneSeed.lean)
installs the canonical Fanout row from cell h−2N through h at
physical sites I−2N through I. The right tail is blank. When
h≤2N this includes the entire Fanout word. The western installation
uses the boundary history of u followed by zero, regardless of b.
[Roll](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorVaneRoll.lean)
proves changing b changes just site I, including in the canonical
Fanout encoding. The strict controller history agrees exactly on
the two choices.

At every t<N the three raw sites ending at I−t contain

```text
carry(observe(u,t)), 0, Q(t)
```

where Q(t) is the active word's highest tap. Rule 30 writes their
XOR at I−t−1. Any 2^m consecutive samples from this moving site
through time N recover the whole active word, using the ordinary
Beacon trace decoder at that phase. The raw writes, reads and the
subsequent eastern returns are in
[Run](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorVaneRun.lean).

Choose N = s+1 where s is any multiple of 2^(m+1).
Then Q(N) = b XOR carry(u). The carry function has odd truth-table
parity by [Beacon.Key](../../../Rule30/WatchHeadBeaconKey.lean), so every
lower digit can change the stationary result. Changing a lower
digit can change multiple encoded cells and the installed controller.
Only the highest digit has the one-site input guarantee.

## Physical intervention

The unedited detector sees its first `01` at the Fork deadline if
Q(N) is high and stays silent forever if low.
[Live](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorVaneLive.lean)
allows a single raw flip at (t,I−t) for any 0≤t≤N. Every later
incoming sample is then complemented, the western controller stays
in place and the opposite detector result follows. No correction
to the evolving register on the east is required.
[Loose](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorVaneLoose.lean)
allows an arbitrary finite suffix beyond the incoming bit.

On the ordinary orbit, when h≤2N, every multiple of 2^(h+1)
brings back the full word on the east at positions
I−h+tap(i)+t. This holds even after the alarm.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorVaneCycles
python3 -m research double_relay_bobbin_track_quiet_anchor_vane
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor_vane.py'
```

The three-bit replay uses two full cycles and d=3. Words 010 and
011 differ only at site 4930. Their traces end at tick 17 at
site 4913. The latter gives a first alarm at 12311. Intervening at
any one of the 18 samples exchanges the outcomes. Python checks
through the deadline plus 64. Infinite silence is a Lean result.
