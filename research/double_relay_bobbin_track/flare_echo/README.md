# A single Flare launch forces infinitely many stationary reports

Read **sites −5 through 1 simultaneously on every tick**. Pack them
with site −5 as the low bit. Report whenever this number falls outside

```text
110, 35, 52, 23, 112, 24, 45, 36, 62, 3, 68
```

On **any** [armed Flare receiver](../../compass_queue/flare/README.md), the first
report coincides exactly with the original spatial `0011`. If that word
never arrives, every reading stays in the list forever. If the first
report occurs at tick F, for **every** natural number k at least one
report occurs in the closed interval

```text
[F + 26k, F + 39k].
```

Thus the observer can miss arbitrarily many early reports and still
recover the positive answer. Starting s ticks after F, it waits at most
⌊s/2⌋ + 38 more ticks. There is no claim of constant gaps or of infinitely
many occurrences of `0011` itself.

No command index, phase estimate, alarm date or earlier reading enters
this test. The repeated reports all come from one freely evolving
trajectory. The result tolerates an arbitrary wait for a first qualifying
contact and arbitrary data east of the four armed cells.

## Why one wave suffices

The list consists of the eleven possible phases of the periodic Flare
background. Their five interior bits are all different. In a valid
Rule 30 transition the seven sites determine the five interior sites
one tick later. Consequently a succession of quiet readings has to
advance through the correct phases in order.

Rule 30 gives the missing cell on the left from the two known
neighbors and the next row's output. A run of d+1 quiet ticks therefore
forces d **additional cells west** of the initial seven sites to match
the same background on that initial row.

At F + 26k the original wave forces `0011` another 13k cells west.
That word contradicts the background there. If the original station
were quiet throughout the next 13k ticks, including both endpoints,
the reconstruction would force this impossible match. This argument
uses the continuing physical motion of the same front. The detector
itself only reads the seven fixed sites.

The Lean proofs are [extendsWest](../../../Rule30/DoubleRelayBobbinTrackFlareEcho.lean)
and [crossing, result, echo and gap](../../../Rule30/DoubleRelayBobbinTrackFlareEchoWave.lean).
[Reports and Verdict](../../../Rule30/DoubleRelayBobbinTrackFlareEchoRecord.lean)
also describe complete diagnostic histories with interventions.

## Generated heads and delayed contacts

[Intercept](../../flare/intercept/README.md) runs the two rules (ε, 01). For m ≥ 1
the word (01)ᵐ is productive and the detector never reports. On
(01)ᵐ0 the first report is 572(4m+1)+40, exactly 40 ticks after
exhaustion. On a separate copy, change only the observed moving cell at
any command from the first wholly generated tape through exhaustion.
Every seven-site reading is now quiet, including those before the
intervention. [intercept, language and suppressed](../../../Rule30/DoubleRelayBobbinTrackFlareEchoIntercept.lean)
prove this for all m. The layout uses the final input symbol to install
a moving pulse, so the generated-bit intervention tests its continued
causal role. The input family is restricted.

[Bobbin with two banks](../../flare/bobbin_two/README.md) gives the same recurrence
criterion for every binary tape containing at most two ones.
[Eleven](../../flare/bobbin_eleven/README.md) supplies a case with a generated FIFO
read and ten missed packets before acceptance. At station n = 0 the
finite replay gives these dates.

| Run | First reports |
| --- | --- |
| `001000` | Permanently quiet |
| `010000` | 1349, 1351, 1352, 1354 |
| Change moving head at tick 129, site 188 | 1536, 1538, 1539, 1541 |
| Change terminal read at tick 265, site 324 | 1415, 1417, 1418, 1420 |

The two edits are independent diagnostics. [two and eleven](../../../Rule30/DoubleRelayBobbinTrackFlareEchoBobbin.lean)
prove the exact first dates and recurrence intervals for every n.
Add 26n to each first date and 13n to each edit site. Both changes delay
the first alarm. The source installations of these two examples have
identical western clock material, and differ at just two bank pins.

## Other unmodified installations

* [Reel Full](../../compass_queue/flare_reel_full/README.md) handles every finite word
  for (00, 01). [replay and reports](../../../Rule30/DoubleRelayBobbinTrackFlareEchoReel.lean)
  give recurrence exactly on exhaustion. The first report is two ticks
  after Reel's original horizontal `000`.
* [Mount](../../flare/partial/README.md) permits any cyclic program and any input.
  [partialAlarm and during](../../../Rule30/DoubleRelayBobbinTrackFlareEchoMount.lean)
  prove that even one report implies exhaustion. Reports recur exactly
  when the queue exhausts and all actually executed writes have lengths
  divisible by the phase count. They remain absent through each reached
  command. [Aligned programs](../../flare/mount/README.md) have full equivalence.
* [Bell](../../quick_library/steer_switch_bell/README.md) uses a moving register.
  [program, actions and attempts](../../../Rule30/DoubleRelayBobbinTrackFlareEchoBell.lean)
  give recurrence iff the final bit is low, including the experiment
  that changes one pin per selected instruction. For requests `00100`
  both encodings first report at 26,825. All-zero requests stay quiet.

The constructions keep the existing input encoders, simulation limits
and guard conditions. In particular the Mount alarm still misses
misaligned halting computations. A general runtime sender remains open.

## Verification

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.FlareEcho`.

```sh
lake build Rule30.DoubleRelayBobbinTrackFlareEchoMount Rule30.DoubleRelayBobbinTrackFlareEchoBell
lake build Rule30.DoubleRelayBobbinTrackFlareEchoIntercept Rule30.DoubleRelayBobbinTrackFlareEchoBobbin
python3 -m research double_relay_bobbin_track_flare_echo --bell 00100
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_flare_echo.py
```

The replay derives the eleven quiet readings from the period-143 word,
checks every transition and both possible neighbors, and tests each
complete recurrence interval in its finite horizon. It samples the
western copies separately to verify the geometric explanation.
