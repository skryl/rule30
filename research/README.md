# Rule 30 studies and experiments

[Browse by topic](#topics) · [Lean proof map](../Rule30/README.md) · [Build guide](../guide/build.md) · [Research handoff](project/handoff/README.md)

## Try two queues

Run these commands from the repository root with Python 3.10 or later.
The [reference simulator](general/rule30/README.md) uses the standard library.

```sh
python3 -m research rule30 000
python3 -m research rule30 0101 --ones 2 --steps 8
```

The first queue empties at tick 12. The second grows because every one
it reads adds two ones. The last column shows the queue tracked by a
separate interpreter. The observed bit or halt comes from Rule 30.

If a script name is shared, include its study folder. For example,
`python3 -m research complexity.switch --help` and
`python3 -m research spool.switch --help` run different studies.
A bare `switch` lists the available choices. The same names work with
`python3 -m research.catalog --find`.

## Follow a result

| Question | Read the study | Check the mathematics |
| --- | --- | --- |
| How do two counters become a fixed eight-rule program? | [The cyclic tag compiler](double_relay_bobbin_track/overview/README.md) | [The fixed table and its inputs](../Rule30/DoubleRelayBobbinTrackFixed.lean) |
| What can an external reader verify? | [The external test](../guide/universality.md) | [The reduction](../Rule30/TrackPairReadSnapshotTheorem.lean) |
| Why do short patterns give false alarms? | [Recurring words in space and time](track/snapshot_cook/README.md) | [The obstruction on compiled inputs](../Rule30/TrackSnapshotCookAllCM.lean) |
| Can a fixed right-edge window suffice? | [Reader requirements](project/handoff/README.md) | [Two indistinguishable runs](../Rule30/TrackSnapshotLimitCM.lean) |
| How can two changing operands choose the next command? | [A five-rule queue](bobbin/shunt/README.md) | [All four operand pairs](../Rule30/BobbinShuntResult.lean) |
| How far does physical counter feedback work? | [Binary arithmetic](penta_toll_swift/ripple/README.md) · [Alternating transfers](penta_toll_swift/transfer/README.md) | [A returning bit](../Rule30/PentaTollSwiftBootSoloRipple.lean) |

The **external reader** verifies proposed queue histories and checks the input
against a block of cells. A [control using Rule 60](general/rule60_control/README.md)
shows how a reader can supply the computational power in this model.
A fixed local alarm for arbitrary programs remains open. See the
[proof plan](project/proof_plan/README.md) and [worked programs](../guide/computations.md).

## Find imports, tests and proofs

Look up a study ID from the simulator, the original script name or a
study folder. The last command finds notes that cite a Lean module.

```sh
python3 -m research.catalog --find BOBBIN_SHUNT
python3 -m research.catalog --find bobbin_shunt.py
python3 -m research.catalog --find penta_toll_swift/transfer
python3 -m research.catalog --find Rule30.TrackPairReadSnapshotTheorem
```

A single match lists its note, Python imports, matching test commands and
Lean references. For the five-rule example you can check the experiment
and build the theorem independently.

```sh
python3 -m unittest discover -s tests -p 'test_bobbin_shunt.py'
lake build Rule30.BobbinShuntResult
```

The launcher accepts the original script name with or without `.py`.
To import it, replace path separators with dots and drop the extension.
For example, compute three rows on sites −2 through 2.

```python
from research.general.rule30.rule30 import Row

for cells in Row("1").cone(-2, 2, 2):
    print(*cells, sep="")
```

The output is `00100`, `01110`, then `11001`. A dash in a topic table
means the study has no companion script or no matching Lean file named in
the note. The catalog lists tests named after the scripts. For shared
tests, search [tests](../tests/) for the import path. Some experiments
also use [native code](../native/).

## Add a study

Create `research/<topic>/<study>/README.md` with a title and place the
scripts beside it. Use a unique script name. Keep existing study IDs,
folder names and filenames stable for the site and Python imports. The
`overview` folder holds a topic's original base study.

Add new topics to `SECTIONS` in [catalog.py](catalog.py). If a note needs
a clearer public title, put it in [study-titles.json](study-titles.json)
under its study ID. Run `python3 -m research.catalog` to regenerate the
topic pages and the tables below. Run `python3 -m research.catalog --check`
to verify them without writing. The [Makefile](../Makefile) target
`research-check` also checks the site index.

## Topics

[Halting tests and their assumptions](#halting-tests-and-their-assumptions) · [Cyclic tag systems](#cyclic-tag-systems) · [Two-counter machines](#two-counter-machines) · [Logic gates and circuits](#logic-gates-and-circuits) · [Storage and repeated computation](#storage-and-repeated-computation) · [Signals and timing](#signals-and-timing) · [Halt signals and false alarms](#halt-signals-and-false-alarms)

### Halting tests and their assumptions

| Topic | Studies | Scripts |
| --- | ---: | ---: |
| [Research status, open questions and proof strategy](project/README.md) | 3 | 0 |
| [Rule 30 dynamics, gates and small programs](general/README.md) | 179 | 486 |
| [Reading a cyclic tag queue at successive returns](compass_queue/README.md) | 78 | 73 |
| [Compiling two counters into eight cyclic tag rules](double_relay_bobbin_track/README.md) | 155 | 150 |
| [Reading the eight-rule system from moving cells and fixed columns](track_pair_read/README.md) | 7 | 11 |
| [Halting signals and recurring patterns on eight-rule runs](track/README.md) | 66 | 148 |

### Cyclic tag systems

| Topic | Studies | Scripts |
| --- | ---: | ---: |
| [Encoding four-letter tag tables in eight phases](tag/README.md) | 1 | 1 |
| [Stationary reads of generated queues](cyclic/README.md) | 27 | 27 |
| [Feedback and delayed decisions in a five-rule queue](bobbin/README.md) | 43 | 434 |
| [Circuits and return times in the five-rule queue](forward_loom_bobbin/README.md) | 41 | 40 |
| [Encoding two counters with five binary appendants](penta/README.md) | 65 | 63 |
| [How a generated bit selects the next append](tag_relay/README.md) | 14 | 16 |
| [Sixteen-phase control and fixed receivers](tag_relay_apex/README.md) | 52 | 58 |

### Two-counter machines

| Topic | Studies | Scripts |
| --- | ---: | ---: |
| [Counter instructions, zero tests and bounded simulations](two/README.md) | 55 | 49 |
| [Boolean formulas for bounded halting](two_reach/README.md) | 18 | 21 |
| [Base-six encodings of instruction histories](two_six/README.md) | 34 | 33 |
| [Executing counter tables with an external clock](two_ray/README.md) | 3 | 6 |
| [Reusing counter values and branch decisions](two_feedback/README.md) | 13 | 17 |
| [Signed counters and comparisons of arrival times](double/README.md) | 21 | 22 |
| [Counter feedback and a fixed interpreter](double_relay/README.md) | 72 | 70 |
| [Spatial counters and conditional writes](double_tape/README.md) | 65 | 64 |
| [Five-state controllers and stationary readout](double_tape_pent/README.md) | 37 | 37 |
| [Returning bits, binary arithmetic and transfers between counters](penta_toll_swift/README.md) | 30 | 34 |

### Logic gates and circuits

| Topic | Studies | Scripts |
| --- | ---: | ---: |
| [Signal collisions, first matches and bounded verification](collision/README.md) | 10 | 10 |
| [Local transformations of controlled strips](transit/README.md) | 36 | 32 |
| [Timed gates, registers and delay lines](quick/README.md) | 24 | 26 |
| [Arithmetic, switching and stored operands](quick_library/README.md) | 30 | 31 |
| [Remote inputs to programmable Boolean gates](drum/README.md) | 46 | 44 |
| [Passing a computed bit to the next gate](forward/README.md) | 34 | 35 |
| [Write-once control and repeated circuit updates](forward_loom/README.md) | 105 | 89 |
| [Rule 110 gates with delayed inputs](forward_loom_braid/README.md) | 27 | 28 |
| [Chaining Rule 110 gates through storage and return paths](moving_reel/README.md) | 49 | 49 |

### Storage and repeated computation

| Topic | Studies | Scripts |
| --- | ---: | ---: |
| [Reading registers after writes and resets](compass/README.md) | 57 | 57 |
| [Growing counters, transfers and zero tests](compass_growth/README.md) | 59 | 59 |
| [Persistence and updates of register values](watch/README.md) | 16 | 17 |
| [Rewriting hidden bits and reading them again](watch_head/README.md) | 39 | 40 |
| [Paired writes and computed memory addresses](quad/README.md) | 32 | 31 |
| [Stored choices and instruction selection](march/README.md) | 9 | 9 |
| [Writing into blank space and returning stored bits](motor/README.md) | 8 | 8 |
| [Moving registers and repaired communication links](moving/README.md) | 8 | 9 |

### Signals and timing

| Topic | Studies | Scripts |
| --- | ---: | ---: |
| [Generating and repairing relay chains](canal/README.md) | 21 | 21 |
| [Sending queue writes to stationary receivers](watch_head_canal/README.md) | 116 | 113 |
| [Signal reloads and one-column observations](coupler/README.md) | 77 | 142 |
| [Local triggers, hidden inputs and generated branches](hidden_tile/README.md) | 110 | 130 |
| [Ordered returns and fixed alarms](penta_toll/README.md) | 7 | 9 |
| [Eastern inputs and repeated queue pickups](penta_toll_east/README.md) | 22 | 20 |
| [Data-dependent launch times and oscillator signals](tempo/README.md) | 20 | 20 |
| [Clock division and synchronization on the eight-rule queue](track_chime/README.md) | 45 | 37 |

### Halt signals and false alarms

| Topic | Studies | Scripts |
| --- | ---: | ---: |
| [Marking commands and comparing generated records](compass_bell/README.md) | 87 | 89 |
| [Interrupting a local oscillator at queue exhaustion](compass_bell_seven_sound/README.md) | 37 | 37 |
| [Stationary gates and delayed queue alarms](copper/README.md) | 52 | 48 |
| [Recognizing packet boundaries and checking signal range](copper_guard/README.md) | 52 | 37 |
| [Stationary clocks triggered by moving commands](flare/README.md) | 26 | 25 |
| [How a mark stops a local oscillator](quick_stop/README.md) | 40 | 38 |
| [Reading generated queue heads at a fixed site](queue_dial/README.md) | 82 | 81 |
| [Rejecting false alarms at queue deletions](queue_veto/README.md) | 54 | 46 |
| [Start markers and bounded-speed observers](track_flag/README.md) | 9 | 12 |
| [Stationary receivers and one-register readers](track_lyric/README.md) | 15 | 17 |
| [False alarms and the memory needed by a detector](track_quorum/README.md) | 11 | 12 |
