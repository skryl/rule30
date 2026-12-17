# A generated Queue mark drives arbitrarily many physical choices

Fir connects [Reed](../reed/README.md) to
[Pivot Port](../../compass_bell/crest_pivot_port/README.md).
At tick 4852 **the selector of the first lookup is the stored
mark on a generated Queue head**. The ordinary Rule 30 evolution
then uses that selector to read one of two literal entries. Its
result selects an entry at the next lookup, and so on through
any finite number of choices. The alarm checks six zeros at sites
−14 through −9 on every tick.

## Input and timing

The first two bits ab form the Queue tape for appendants (ε, 1)
with phase 0 marked. The next two bits are the terminal entries
lr. Every subsequent pair supplies one lookup in execution order.
The installer uses no intermediate selector or forecast alarm time.

The launch discards a. The writer reads b at tick 6 or 2
according as a is zero or one. If b is one, a generated one
arrives at tick 790 or 786. If b is zero, this launch instead
finds an empty tape at tick 54 or 50. The selector describes
this **third launch**. An initial mark on a is ignored.

For k lookup pairs before the terminal pair, put h = 54233 + 87k.
All Queue commands use coordinates relative to h.
[Ready.generated](../../../Rule30/HiddenTileFirQueue.lean) identifies the
physical selector at h+1 with the third marked predicate. For
i from 0 through k−1 the site j = h+1−7i holds the current
selector at tick 4852+7i. Sites j−4 and j−7 hold the first entry
and the complemented second entry. At tick 4852+7(i+1), site j−7
holds the chosen entry.

At T = 373345 + 551k the terminal pair is available at −28
(complemented) and −21, with selector s at −9. The first alarm
occurs as follows. A dash means permanent silence.

| lr | s = 0 | s = 1 |
| --- | ---: | ---: |
| 00 | — | — |
| 01 | — | T + 20 |
| 10 | T + 22 | — |
| 11 | T + 18 | T + 24 |

[Set.result](../../../Rule30/HiddenTileFirPort.lean) excludes premature
hits during the entire computation, including the Queue run.
The finite patch starts at −1493414 − 2204k, contains
1552636 + 2291k cells and has the same two exteriors as Alder.

## The handoff

The general result [Ready.output](../../../Rule30/HiddenTileFirGate.lean)
allows **any prescribed row strictly west of the selector** at
tick 4852. At tick 4849 the stored state supplies a common pair
at h−1 and h. One tick later sites h through h+3 contain 000
followed by the complemented mark. A two-tick inverse prepares
the remaining cells, preserving the desired selector polarity.
Only the installation uses inverses. The chosen continuation is
independent of both tape bits.

At fixed a the two input values of b differ in just their physical
Queue tap by [oneBit](../../../Rule30/HiddenTileFirCode.lean). At each
lookup or terminal test, changing the source entries amounts to
changing exactly the relevant sites over the entire actual row
at the test time by [entries and terminal](../../../Rule30/HiddenTileFirEntries.lean).

On b = 1, flip one writer or generated head in a separate run.

| Contact | a = 0 | a = 1 |
| --- | --- | --- |
| Writer | tick 6 at h+72 | tick 2 at h+71 |
| Generated | tick 790 at h+849 | tick 786 at h+849 |

[Set.writer and Set.child](../../../Rule30/HiddenTileFirVeto.lean)
prove that either change delivers selector zero with the prescribed
western row intact. If each successive pair has distinct entries,
the altered selector stays opposite throughout all lookups. With
terminal pair 01 either veto then reverses eventual detection.

This is a single generated mark feeding an unbounded finite list
of preinstalled choices. The choices do not append commands to
the Queue. Running through arbitrarily many generated Queue heads
to reach an unknown first mark remains open.

## Reproduction

Import Rule30.HiddenTileFirEntries. The full replays use only
ordinary Rule 30 light cones, plus the indicated single edit
in diagnostic runs.

~~~sh
make hidden_tile_pin orbit_fast
python3 -m research hidden_tile_fir 0101100110
python3 -m research hidden_tile_fir 0101100110 --veto writer
python3 -m research hidden_tile_fir 0101100110 --veto child
python3 -m unittest discover -s tests -p test_hidden_tile_fir.py
~~~

The ordinary selectors are 1001 and the first hit is at 375018.
Both vetoes give 0110 and permanent silence. The short tests
check the transfer and choices on all four Queue inputs.
