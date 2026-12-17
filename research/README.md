# Rule 30 research

[Project overview](../README.md) · [Research handoff](project/handoff/README.md) · [Proof plan](project/proof_plan/README.md) · [Build guide](../guide/build.md)

Each topic links to a table of studies. Open a study to read the note and
find its scripts together. A dash means the note has no separate script in
its folder. Formal proofs live in [Rule30](../Rule30/), tests in
[tests](../tests/) and C++ sources in [native](../native/).

## Where to start

| Question | Start here |
| --- | --- |
| How do I run a small program? | [Rule 30 and the reference queue](general/rule30/README.md) |
| How does the universal source compile? | [The eight-rule cyclic tag system](double_relay_bobbin_track/overview/README.md) |
| What can one row tell us? | [Proof and reader requirements](https://rule30.computer/rule30-proof.pdf) · [Lean theorem](../Rule30/TrackPairReadSnapshotTheorem.lean) |
| Why can a short signal give a false alarm? | [Recurring spatial and temporal words](track/snapshot_cook/README.md) |
| What can five rules do? | [Queue feedback](bobbin/shunt/README.md) · [Delayed decisions](bobbin/hinge/README.md) |
| Can a counter feed its output back? | [Two-counter transfers](penta_toll_swift/transfer/README.md) |
| Where are the detailed examples? | [Programs and halt experiments](../guide/computations.md) |

## Run a script

Use Python 3.10 or later from the repository root. The launcher accepts the
script's original name with or without the `.py` extension. Arguments after
the name go to that script. For example, compare a halting queue and a
growing queue with the same simulator.

```sh
python3 -m research rule30 000
python3 -m research rule30 0101 --ones 2 --steps 8
python3 -m unittest discover -s tests -p test_rule30.py
```

The first queue empties at tick 12. The second adds two ones whenever it
reads a one. For Python imports, use the path from the repository root,
for example `from research.general.rule30.rule30 import Row`.

## Add a study

Create `research/<topic>/<study>/README.md` with a title and place any
companion scripts beside it. Use a unique script name so the launcher
can find it. The folder `overview` holds a topic's original base study.
Existing study keys are used by the website, so preserve them when moving files.
Run `python3 -m research.catalog` to refresh these tables and
`python3 paper/structure-index.py` to refresh the website links.

## Topics

| Topic | Folders | Scripts |
| --- | ---: | ---: |
| [Bobbin](bobbin/README.md) | 13 | 12 |
| [Canal](canal/README.md) | 21 | 21 |
| [Collision](collision/README.md) | 10 | 10 |
| [Compass](compass/README.md) | 57 | 57 |
| [Compass Bell](compass_bell/README.md) | 87 | 89 |
| [Compass Bell Seven Sound](compass_bell_seven_sound/README.md) | 37 | 37 |
| [Compass Growth](compass_growth/README.md) | 59 | 59 |
| [Compass Queue](compass_queue/README.md) | 78 | 73 |
| [Copper](copper/README.md) | 52 | 48 |
| [Copper Guard](copper_guard/README.md) | 52 | 37 |
| [Coupler](coupler/README.md) | 62 | 60 |
| [Cyclic](cyclic/README.md) | 27 | 27 |
| [Double](double/README.md) | 21 | 22 |
| [Double Relay](double_relay/README.md) | 72 | 70 |
| [Double Relay Bobbin Track](double_relay_bobbin_track/README.md) | 155 | 150 |
| [Double Tape](double_tape/README.md) | 65 | 64 |
| [Double Tape Pent](double_tape_pent/README.md) | 37 | 37 |
| [Drum](drum/README.md) | 46 | 44 |
| [Flare](flare/README.md) | 26 | 25 |
| [Forward](forward/README.md) | 34 | 35 |
| [Forward Loom](forward_loom/README.md) | 105 | 89 |
| [Forward Loom Bobbin](forward_loom_bobbin/README.md) | 41 | 40 |
| [Forward Loom Braid](forward_loom_braid/README.md) | 27 | 28 |
| [General](general/README.md) | 140 | 152 |
| [Hidden Tile](hidden_tile/README.md) | 106 | 87 |
| [March](march/README.md) | 9 | 9 |
| [Motor](motor/README.md) | 8 | 8 |
| [Moving](moving/README.md) | 8 | 9 |
| [Moving Reel](moving_reel/README.md) | 49 | 49 |
| [Penta](penta/README.md) | 65 | 63 |
| [Penta Toll](penta_toll/README.md) | 7 | 9 |
| [Penta Toll East](penta_toll_east/README.md) | 22 | 20 |
| [Penta Toll Swift](penta_toll_swift/README.md) | 14 | 19 |
| [Project](project/README.md) | 3 | 0 |
| [Quad](quad/README.md) | 32 | 31 |
| [Queue Dial](queue_dial/README.md) | 64 | 62 |
| [Queue Veto](queue_veto/README.md) | 54 | 46 |
| [Quick](quick/README.md) | 24 | 26 |
| [Quick Library](quick_library/README.md) | 30 | 31 |
| [Quick Stop](quick_stop/README.md) | 40 | 38 |
| [Tag](tag/README.md) | 1 | 1 |
| [Tag Relay](tag_relay/README.md) | 14 | 16 |
| [Tag Relay Apex](tag_relay_apex/README.md) | 52 | 58 |
| [Tempo](tempo/README.md) | 20 | 20 |
| [Track](track/README.md) | 53 | 47 |
| [Track Chime](track_chime/README.md) | 45 | 37 |
| [Track Flag](track_flag/README.md) | 9 | 12 |
| [Track Lyric](track_lyric/README.md) | 15 | 17 |
| [Track Pair Read](track_pair_read/README.md) | 7 | 11 |
| [Track Quorum](track_quorum/README.md) | 11 | 12 |
| [Transit](transit/README.md) | 36 | 32 |
| [Two](two/README.md) | 55 | 49 |
| [Two Feedback](two_feedback/README.md) | 13 | 17 |
| [Two Ray](two_ray/README.md) | 3 | 6 |
| [Two Reach](two_reach/README.md) | 18 | 21 |
| [Two Six](two_six/README.md) | 34 | 33 |
| [Watch](watch/README.md) | 16 | 17 |
| [Watch Head](watch_head/README.md) | 39 | 40 |
| [Watch Head Canal](watch_head_canal/README.md) | 116 | 113 |
