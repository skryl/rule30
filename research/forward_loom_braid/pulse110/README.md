# Three computed inputs on every turn and a local oscillator break

[Open the interactive run at tick 96](https://rule30.computer/#circuits?demo=growth&mode=pulse110&t=96)

An eight-cell station turns three actual Rule 30 cells into three
new cells. Every output depends on every input. On its ordinary
instruction, the third output is exactly the Rule 110 update of the
incoming triple. The three answers occupy the next three inputs on
the same orbit. The normal run can repeat forever with **no new
payload or intervention**.

There is a second instruction that enables a phase change. It acts
only when it meets the right data on the four-state cycle. The
heartbeat then misses a high. A local vertical pattern detects the
same event without counting the turns or tracking the state.

The oscillator moves west. Its enable stream is set at initialization.
This is a closed finite-state loop. It does not simulate unbounded
Rule 110 rows, and the alarm is for that loop's phase change.
Rule 30 universality and an intrinsic universal halt signal remain open.

## Try the ordinary orbit

```sh
python -m research forward_loom_braid_pulse110 000000000000
python -m research forward_loom_braid_pulse110 000001000000
python -m research forward_loom_braid_pulse110 100000000000
python -m unittest discover -s tests -p 'test_forward_loom_braid_pulse110.py'
```

Each digit selects the command for one turn. Zero means ordinary,
one means enabled. All examples start at 111.

| Program | Raw heartbeat including initial bit | Alarm start ticks |
| --- | --- | --- |
| 000000000000 | 1010101010101 | None |
| 000001000000 | 1010100101010 | 90 |
| 100000000000 | 1010101010101 | None |

The enable at turn five meets 000. The enable at turn zero meets 111
and has no effect. The local test starting at tick 90 finishes at tick
96, twelve ticks before the missed high at tick 108.

## The moving circuit

At turn k the time is T = 18k and the origin J = −9k. Cells A, B and C
lie at J+7, J+5 and J+4. The eight-cell station is the little-endian
word `128*A+32*B+16*C`. The command occupies J−27 through J−1.

| Command | Word | Output A | Output B | Output C |
| --- | ---: | ---: | ---: | ---: |
| Ordinary | 8080241 | 42 | 59 | 110 |
| Enabled | 5244898 | 58 | 42 | 111 |

The output numbers are truth tables indexed by `4*A+2*B+C`,
least significant entry first. At T+18 the three answers are at
J−2, J−4 and J−5, exactly the next inputs. These equations hold for
all eight triples, arbitrary future commands and every eastern
exterior. On the four recurring states they simplify as follows.

| Incoming ABC | Ordinary next ABC | Enabled next ABC |
| --- | --- | --- |
| 111 | 000 | 000 |
| 000 | 010 | 001 |
| 010 | 001 | 001 |
| 001 | 111 | 111 |

The ordinary cycle is `111 → 000 → 010 → 001 → 111`. At any 111
on this cycle, changing any one incoming cell flips the immediate
Rule 110 answer. The new triple stays different from the unchanged
triple at every later turn. To test this, use `--index 4 --replace 0--`,
`--index 4 --replace=-0-` or `--index 4 --replace=--0`.
These are diagnostic reruns. The ordinary loop uses no edits.

## Detect the phase change

Start at **every ordinary tick t**, including those between turn
boundaries. Choose site `−floor(t/2)`. Keep that same site for the
seven samples from t through t+6. The word `0000010` occurs **if and
only if** t is 18k and instruction k is enabled while its incoming
triple is 000. No turn index or state calculation is needed to choose
which starting times to test. The starting site moves between tests.

Three equivalent checks are available when the sampling times are known.

- The two consecutive B samples at turns k and k+1 are both low.
- At site J the two cells at T+5 and T+6 read 10.
- At T+5 the two sites J−1 and J both read one.

These equivalences assume the stated 111 start with no edits.
The replay checks each vertical window directly using Rule 30,
including those ending after the last programmed turn. The result
does not exclude the same pattern at unrelated sites.

## Installation and proofs

Start y at zero. For each command word q set
`y = _evolve((y << 27) | q, 18)`. For n commands, install
`preload(word(y, 27*n), 18*n, (0,), "auto")` at sites −27n through −1.
The initial station occupies sites 0 through 7. The control tape is
independent of the initial triple.

The Lean files `Rule30/ForwardLoomBraidPulse110*.lean` use namespace
`Rule30.ForwardLoom.Braid.Pulse110`.

- `Gate` and `Turn` prove finite cones, western guards and arbitrary
  substitutions. `Series` and `Period` prove unbounded command streams,
  finite patches, and periodic western tails for eventually periodic
  commands. The period can depend on the commands.
- `Clock` proves the phase table, the exact double low and quiet
  alternation before the trigger. `Local` excludes all false starts
  over all 18 offsets, both commands and all recurring phases.
- `Alarm` proves `Plan.alarmIff`, `Plan.firstAlarm`, `Plan.contacts`
  and perpetual silence for the ordinary command. `Finite` proves
  the same equivalence for every start before tick 18n on a blank
  exterior finite patch.
- `Causal` proves `active`, `liveRule`, `direct` and `persistent`.
  The three physical outputs depend on all three previous cells,
  with permanent sensitivity to a single change at 111.
