# A generated 1 reaches the third trial

Use the same [Dock detector](../dock/README.md) and
[stationary labels](../dock_tag/README.md). The two raw
appendants are now 10 and the empty word. Mark phase one. The
leading 1 appends 10. Each reached trial reads an actual moving
Queue tap on the same ordinary Rule 30 orbit.

Fix any n ≥ 0. One common finite patch between the 533-site wall
and zero background handles all the following tapes.

| Input | Reached trials, stopping at the first 1 |
| --- | --- |
| 1 | generated 1 |
| 1a0 | a, generated 1 |
| 1a0b0 | a, b, generated 1 |
| 1a0b0c followed by n zero pairs | a, b, c |

For length L the first command ends at T = 2 + 76 times 2^(3L).
The detector reads sites 0 through 14 on **every** tick. The three
possible trials are at T, T + 432 and T + 28080. On 10000 these
ticks are 2490370, 2490802 and 2518450. The last one is the first
alarm. On 100000 followed by any n zero pairs, there is no alarm
ever. After the original tape is consumed, this negative run
cycles through tapes 10 and 010, appending 10 every other command.

## Why the generated bit appears

Let M = 6 + 2n. Prepare the silent reference strip at tick T(M).
Translate it east by T(M) − T(L). An original 1 in an odd-numbered
input position toggles the single cell at the negative of its
corresponding trial tick. No absent input position modifies a cell.
In particular, the complete rows for 1, 100, 10000 and the negative
companion are **translations of one identical row**.

For the first absent trial j, L = 2j + 1. The shift is an odd multiple
of 2^(6j+5). This is precisely the period that changes the addressed
tap and preserves all higher rays. For each earlier trial the shift
is an even multiple of its period. This is the same factor of two
that distinguishes the raw wait for 10 from the hypothetical wait
for 00. Both full tapes parse on the moving orbit at their respective
ages. Only the 10 wait is a command of the loaded program.

On 10000, flipping site −28080 immediately after the initial write
suppresses the alarm through tick 2518450. At that tick the fixed
readout still identifies tap 16 and reports a zero. This intervention
is a separate diagnostic. It also works at any later point on the
same incoming ray through the trial itself.

## Proof and replay

Import `Rule30.WatchHeadCanalDockEchoResult` in the
`Sentry.Canal.Dock.Echo` namespace.

* `translated`, `original`, `generated` and `available` prove the uniform
  placement and the parity calculation.
* `works` proves equivalence of the detector, the marked source
  and the raw moving report. `inspected` gives the full individual
  commands. `early` and `visits` exclude extra labels.
* `issue`, `travel` and `child` track the generated symbol from the
  appendant through two intervening phase-one misses. `afterWrite`
  and `interruption` prove the diagnostics. `productive` and `dark`
  certify the infinite silent run.

Build the SIMD runner with `make orbit_fast`. Then try

~~~sh
python -m research watch_head_canal_dock_echo 10000 --ordinary
python -m research watch_head_canal_dock_echo 100000 --ordinary
~~~

The first check reduces the high rays by their certified periods.
The independent `--ordinary` check scans the fixed 15 sites every
tick through the last trial for the given length, starting at zero.
The scan takes the raw initial cone and the detector word. It skips
no intervening ticks and has no access to the parsed queue.

| Input | Checked through | First ordinary hit | With one tap flipped after the write |
| --- | ---: | ---: | ---: |
| 100 | 39,346 | 39,346 | none |
| 10000 | 2,518,450 | 2,518,450 | none |
| 100000 | 19,951,026 | none | 19,951,026 |

The diagnostic stops at the trial it tries to change. When the
first trial itself is the target, it flips one tick earlier on
the same ray. Finite replays omit the lower continuation outside
the observed light cone. The Lean proof supplies the full patch
and the infinite silence guarantee.

The number of candidate taps is still bounded by three. Translation
uses the initial tape length and a common inverse preparation. The
moving Queue interpretation uses the launch age and field lengths.
The stationary alarm needs none of those inputs.
