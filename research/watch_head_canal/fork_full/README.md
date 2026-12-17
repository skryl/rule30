# Four tapes on one physical Fork patch

Choose a two-bit input and leave Rule 30 alone. At every ordinary
tick read sites **0 and 1**. Record the first occurrence of `01`.
No interpretation of a cyclic tag transcript enters this test.

| Tape | First marked source head | State at the relay | First observed 01 |
| --- | ---: | --- | ---: |
| 00 | none | lock at 7,102 | absent through 1,063,869 |
| 01 | 6 | packet at 7,145 | 1,036,049 |
| 11 | 770 | packet at 7,159 | 1,036,192 |
| 10 | 7,090 | packet at 7,230 | 1,063,869 |

Here the cyclic program alternates the appendants 1 and the empty
word, with a mark on reading a one at the second appendant. On 10
the computation visits 10, 01, 1 and 1. Two written generations
participate in that last read. These four trials use a fixed program,
a finite preparation and only two input bits. Distinct first times
alone cannot certify the causal route taken by an alarm.

## Interventions

For each diagnostic, restart with the stated tape. After the stated
tick complement just one physical cell. Apply the same detector on
every tick up to 1,063,869.

| Tape | Diagnostic | Tick | Site | First observed 01 |
| --- | --- | ---: | ---: | ---: |
| 01 | early mark | 6 | 328821 | absent |
| 11 | marked head | 770 | 329585 | **1,036,192** |
| 10 | first miss | 770 | 329585 | absent |
| 10 | first write | 770 | 329575 | absent |
| 10 | parent read | 818 | 329623 | absent |
| 10 | child read | 7090 | 335888 | absent |

The 11 result is a counterexample to a stronger causal claim for
this patch. Its actual mark can be removed and the first report still
arrives on time. The same physical change on 10 removes its late
report through the whole scan.

## Reproduce

~~~sh
make preload_fast orbit_fast
python3 -m research watch_head_canal_fork_full all --scan
python3 -m research watch_head_canal_fork_full 11 --edit bypass --scan
~~~

[The runner](watch_head_canal_fork_full.py) reconstructs one shared
284,148-bit western strip by inverting the terminal word through 7,090
ticks. The inverse uses the same reference drive for all four tapes.
Attach 27 cells with the two input bits at q+22 and q+17, where
q = 328,798. The patch starts at site 44,650. Its western tail
is the period-533 Canal wall and the eastern tail is zero.
`--extra n` moves the patch 41n sites east and adds 129n ticks
to each predicted first time.

The scan uses the ordinary forward light cone of the two fixed
sites, including both tails. No packet timing or precomputed control
sequence is used to advance these rows. The tests also sample six
contacts and the local packet or lock. The replay proves only the
stated finite observations. The [Lean proof](../fork/README.md) extends
the negative cases to all ticks using a lock
invariant.
