# A delayed decision on the original five

Use the [unchanged five rules](../../forward_loom_bobbin/fifo/README.md). Choose a
positive number of counter rounds, a Boolean table on the input, and
any source continuation proved never to empty. There is one decoder
suffix for both outcomes. During the run the two generated bits form a
two-bit counter. At each increment the pair
advances by one modulo four. The low bit always changes. At the end
of the prescribed rounds one regenerated high-order bit determines
whether the queue empties.

The [main results](../../../Rule30/BobbinHingeResult.lean) distinguish two tests.

* **Original physical runs.** A moving reader parses the queue on a
  single Rule 30 orbit. On acceptance the first empty queue occurs
  after the selected command and before the reporting circuit starts.
  The fixed detector then sees 01 at sites 0 and 1. On rejection the
  detector never fires. The first complete sweep of the chosen
  continuation has already been generated when the reader resumes it.
* **Change only the head.** At the selected source command, hold the
  entire remaining queue and phase fixed. Head 0
  leads to survival, and head 1 leads to exhaustion,
  regardless of the original register. The proof supplies a reachable
  source state for each substitution and covers every trajectory that
  reaches that state at the same command. This statement concerns
  source continuations. It does not identify a one-cell edit of the
  physical row implementing the intervention.

## Counter and timing

The [compiler](../../../Rule30/BobbinHingeCompile.lean) applies the existing
synchronized truth-table compiler. Its source board uses literal
copies of input bits. For an input of fixed length the locations and
phase schedule are independent of the values. The table value `a`
sets the starting pair `a1`. With the high-order bit first, successive
generated pairs in each round are

| Table value | First | Second | Third | Fourth |
|---|---|---|---|---|
| 0 | 01 | 10 | 11 | 00 |
| 1 | 11 | 00 | 01 | 10 |

On ordinary sweeps [both operands](../../../Rule30/BobbinHingeDrive.lean)
are commands at phase 2. Each high writes `01000`. The common suffix
shifts the final sweep to start at phase 1. Its high-order position
8377 is then a phase-3 command, writing a single zero if set. The
number of rounds is `q.laps + 1`.

[Substitution](../../../Rule30/BobbinHingeBranch.lean) proves the one-sweep
increment law for **every** independent replacement of the two
operands on an ordinary generated sweep, including the sweep right
before the test. The proof allows arbitrary following data.
[Clearing the penultimate low bit](../../../Rule30/BobbinHingePenultimate.lean)
reverses the later selected bit at the same command number. It also
changes other positions. The halt reversal above instead changes
only the final head, with all remaining positions held fixed.

## The four trajectories

Compress the FIFO by recording the residues of the ones and the
cursor for the next write. Run the last counter frame with its
selected bit set to either value. The cursor histories at the
entrance to the decoder are

| Generated bit | Bit used | Cursor history | Test destination |
|---|---|---|---|
| 0 | 0 | `11343021` | Survive |
| 1 | 1 | `22120143` | Empty |
| 0 | 1 | `21121423` | Empty |
| 1 | 0 | `134342` | Survive |

[Junction.arbitrary](../../../Rule30/BobbinHingeMultiplex.lean) is stronger.
A common suffix can prescribe **four independent FIFO states**,
one on each history. The first three reach their respective states
after the same number of sweeps. The fourth has a separate cleanup
time. The halt test chooses only two destinations.

The [first three banks](../../../Rule30/BobbinHingeRouteBank.lean) use short
packets that leave each cursor history unchanged. Six sweeps select
digit lists and another two sweeps deliver the requested digits.
A correction at the start of each packet preserves the fourth
history. The [fourth bank](../../../Rule30/BobbinHingeDivider.lean) sits
between `11440311` and its inverse on eight-sweep histories. Its
payload vanishes on the first three paths. On the fourth it survives
between two known words.

The [middle insertion theorem](../../../Rule30/BobbinHingeInsert.lean) handles
those two words. For arbitrary fixed FIFO words on the left and
right, a word between them can reset the entire state to any target
after any sufficiently large number of sweeps. It first arranges
to erase the right word. Meanwhile the left word may grow. A
second ordinary cleanup erases its remaining descendants and
installs the target. This makes the four choices independent.

[The head substitution proof](../../../Rule30/BobbinHingeChoice.lean) cuts
the final sweep exactly at command 8377 within the frame. The
preceding commands have made identical writes on both versions
of that frame, leaving precisely the same tail ready for the test.

## Physical scope

The [simulation](../../../Rule30/BobbinHingeSimulation.lean) advances on
one unedited row from the first source command, with a unique
[queue parse at each actual launch](../../../Rule30/BobbinHingeOrbit.lean).
The phase-3 decision and both operands in each preceding ordinary
sweep have parsed before and after queues. The fixed station uses
a [second circuit](../../../Rule30/BobbinHingeControl.lean) on the same
input table. The result agrees with the delayed queue bit.
Changing one physical site at launch changes the later crossing
sample. Changing it at the crossing suppresses the detector.
Neither diagnostic asserts that a modified row still simulates
the source.

On the surviving branch, the chosen continuation may be the
[three-command switching array](../shunt/README.md).
[Hinge.beyond](../../../Rule30/BobbinHingeCycle.lean) then supplies all
four operand pairs in every register arbitrarily far beyond the
fixed alarm budget. The live feedback on this continuation keeps
cycling. It cannot decide a later halt in this family.
The [finite deadline](../../../Rule30/BobbinWeftDeadline.lean) still
decides any installed alarm from the encoded patch. No unbounded
source compiler or universality claim follows.

## Replay

```sh
python -m research bobbin_hinge --rounds 3
python -m research bobbin_hinge --words 14 224411 3312 0
python -m unittest discover -s tests -p 'test_bobbin_hinge.py'
```

The Python replay checks the generated counter frames at their
prescribed phases, both one-bit tests, all packet masks and the
complete cursor paths. It tracks four finite probe payloads,
counting the inverse word by its exact action period. The reported
before and after counts are compressed FIFO digits surrounding
each probe. It separately constructs and runs middle insertions
on short inputs. The large cleanup programs, synchronized input
compiler and physical clock are covered by the Lean proofs.
