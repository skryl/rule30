# A stationary read from arbitrarily deep KEEP records

The [growing record](../archive/README.md) behind the three-bit MARCH
controller can supply a physical decision. For every depth, two ages
of the same installation agree from the entire west through that many
eastern cells. At their respective read entries the **same western
reader** accepts either record. A generated bit controls a fixed
detector at site zero. One run produces a first temporal `010`.
The other stays silent forever.

The construction is compiled for the two ages. It reads a difference
in elapsed KEEP rounds while the three logical inputs remain identical.
The next open problem is to choose and reuse this read from a running
program with independently writable data.

## A single cell suffices to distinguish ages

At age `r` the register has moved to `−13(5+2r)` after `130+52r`
ticks. Align each candidate record with origin zero, then observe
one stationary cell anywhere strictly west of zero.

Even with no reader installed, every two ages yield different traces
at that cell. If the traces agreed, the entire half-row to its west
would stay identical by induction. Each 52 ticks the register moves
another 26 cells west. Eventually its [guaranteed distinguishing
window](../archive/README.md) lies entirely in the region of supposed
agreement. This contradiction gives a bound independent of starting
age. The fixed trace also separates all eight triples jointly with
their ages in a given finite age interval.

To get a pair agreeing through any requested width `w`, compare
`2^w+1` visits eleven waits apart. Two must share the first `w` cells.
The stride of eleven also makes the exterior phase common. Both
ages may be taken as late as desired.

## Routing the first difference

Choose the first tick `t` when the two original traces at relative
site −1 differ. Until then the whole western halves agree. The
compiler works backwards to place a common adapter west of that
site. The prepared reader leaves the original trace through `t`
unchanged on **both** runs. At that tick twelve zeros lie immediately
west of the sampled bit. The [MARCH Spool](../../march/spool/README.md) adapter
moves it into the ordinary Vault register and a release follows.

Both initial rows include an actual warm-up from the same three
literal inputs. Every earlier KEEP transfer retains its complete
eastern data, including the archive. The warm-up lengths differ.
Once aligned, all sites west of the records match exactly. Both
rows use the same period-143 western phase and a blank east. The
detector watches only site zero on every tick from startup. Its
pulse or permanent silence is proved by the Vault front and shield.

## Replay

Start with `010`, use ages 16 and 27 and align both records. The
first differing cell is at offset **355**. The receiver's stationary
sample at site **92,810** first differs 1,224 ticks after each
warm-up.

| Age | Warm-up ends | Sample tick | Sample | First alarm ends |
|---|---:|---:|---:|---:|
| 16 | 962 | 2,186 | 1 | 187,795 |
| 27 | 1,534 | 2,758 | 0 | Never |

In a separate diagnostic, reversing just the generated bit at the
sample tick exchanges the verdicts. The first run becomes silent.
The second alarms at tick 188,367. Neither ordinary run has any edit.
Lean verifies the diagnostic by constructing an alternative initial
row that matches the detector history before the intervention and
the changed row at the intervention.

```sh
lake build Rule30.CouplerArchiveVeto
python3 -m research coupler_archive_alarm 16 27 --full
python3 -m research coupler_archive_alarm 16 27 --full --edit
python3 -m unittest discover -s tests -p 'test_coupler_archive_alarm.py'
```

A longer AVX-512 replay with ages 122 and 144 agreed on **1,762
cells**. At site 502,557 after 7,554 ticks of common reading, the
two answers were zero and one. The second detector first alarmed at
tick 1,020,275. Reproduce it with
`python3 -m research coupler_archive_alarm 122 144 --full`.

The native runner checks the reported pulse and a finite silent
interval. The all-time silent result comes from the proof.

| Lean module | Main result |
|---|---|
| [ArchiveTrace](../../../Rule30/CouplerArchiveTrace.lean) | A stationary trace distinguishes all ages |
| [ArchiveSocket](../../../Rule30/CouplerArchiveSocket.lean) | One western preparation preserves both samples |
| [ArchiveWarm](../../../Rule30/CouplerArchiveWarm.lean) | Whole eastern payload at every earlier transfer |
| [ArchiveRoute](../../../Rule30/CouplerArchiveRoute.lean) | All-time stationary alarm after arbitrary delay |
| [ArchiveCross](../../../Rule30/CouplerArchiveCross.lean) | Pair selection, same phase and opposite outcomes |
| [ArchiveAlarm](../../../Rule30/CouplerArchiveAlarm.lean) | `Socket.arbitrary` assembles the two ordinary executions |
| [ArchiveVeto](../../../Rule30/CouplerArchiveVeto.lean) | `Socket.reversed` checks causal dependence on one cell |
