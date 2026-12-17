# One generated bit drives two physical outputs

During the first regenerated X, the [Bisect](../quiet_anchor_bisect/README.md)
scanner exposes a live decision on a right-moving ray. **Fork** sends
that same cell west to a stationary `01` detector while retaining the
east ray for the next two commands. The two outputs share one
uninterrupted Rule 30 trajectory.

* [Fork.one](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorForkRoute.lean)
  flips the single launch cell. It reverses the eventual fixed alarm
  and the second resumed physical command. The first resumed head
  stays low. The change in external tail-counter update is 32.
* [Fork.two](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorForkRoute.lean)
  changes the two outgoing cells independently on **any** common
  time slice strictly after launch through the width-only tick T.
  The western edit switches just the alarm. The eastern edit switches
  just the second command. `outcomes` proves all four combinations.
* [Fork.correct](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorForkMount.lean)
  covers the unedited computation for every supported label and
  both independent controls. It gives a first `01` at the common
  deadline exactly on halt, and permanent silence otherwise.

## A generic return path

Take any finite upper word x in increasing-site order. Read its low
bit after n rightward frame ticks. Let d be the number of westward
copy steps and require n+d even for the finite encoding. Write

```text
b = n+d+560                  g = 2·floor((b+2)/3)+2
J = d+230+12g               deadline = b+30g+31
```

The upper word starts at site J−n. At time n it presents a bit at J.
At time n+j, for 0 ≤ j ≤ d, the bit is copied to site J−j while the
original right-moving ray passes J+j. Each westward step uses a zero
insert and a false pulse in the Motion compiler. Rule 30 maps the
triple `00a` to a. A fixed loader and three-cycle then connect the
copy to the stationary detector.

[Coast](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorForkCoast.lean)
and [Cable](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorForkCable.lean)
prove this for arbitrary upper words, including the absence of early
false alarms. [Seed](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorForkSeed.lean)
gives the finite encoding with a period-155 west and zero east.
The inverse scan uses the strict history of the upper pair at ticks
0 through n−1. No cell at or after launch is required by the compiler.
At launch the entire strict west agrees for all x.

[Edit](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorForkEdit.lean)
isolates a single western edit. Any simultaneous flip strictly east
of the copy leaves the stationary answer unchanged. [Split](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorForkSplit.lean)
tracks both outgoing rays. At j > 0 their sites differ by 2j. One
edit at j = 0 reaches both.

## Two calendars for regenerated words

Use the original generated-marker tick U or its common repeat P as
n. In either case put d = T+1−n. Both modes give the same absolute
western sites from P onwards and the same deadline across every
input of this width. The early mode makes the original generated
marker causal for the fixed alarm. The later mode keeps **every**
appointment, launch site and cable site independent of the label
and controls. The prefix rail can still depend on earlier history.

[Commands](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorForkCommands.lean)
retains all K earlier reads on the installed board and checks the
repeated marker and the resumed head sequence. The external Quiet
receiver uses retry parameter 2^98 and its zero continuation after
halt. Interventions are diagnostic. They are absent during the normal
run. The construction handles a scheduled generated marker in this
specialized scanner. Detecting an arbitrary program at an unbounded
unknown halt time remains open.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorForkRoute
python3 -m research double_relay_bobbin_track_quiet_anchor_fork
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor_fork.py'
```

The reduced rank-six clock fixture uses no FIFO. Launch occurs at
tick 197, site 6895. At tick 261 the two copies occupy sites 6831
and 6959. All four inputs undergo a launch flip and all four
simultaneous edit choices. Python checks every cable tick, samples
the east at tick 389 and tests every tick of the stationary detector
through 17417. The only observed first-hit time is 17353. Lean
covers permanent silence, all cable lengths and the actual generated
X with resumed commands.
