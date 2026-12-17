# Fastest first signal through the Canal

A receiver 41 cells west of a sender must wait **at least 129 ticks**
after a delayed contact at the sender. A delay here means 16 or more
initial quiet ticks. This is a speed limit for every eastern half-row
on the [Canal](../../watch_head_canal/overview/README.md) medium.

Prepare the medium up through a station `b`, in any phase. Measure
`01` at each pair of cells `b−41n, b−41n+1`. Suppose the first match at
the sender is on tick T ≥ 16. If the first match at station n is on
tick U, the [time theorem](../../../Rule30/QueueVetoSpeed.lean) gives

```text
U = T + 129n + 13k,  k ≥ 0.
```

The ordinary packet reaches equality at every station. The theorem
also allows suppressed signals and extra whole clock periods. It
makes no assumption about the eastern state at launch.

## Immediate contacts

Earlier first matches can occur in other phases. For n ≥ 1 the general
formula is `U = T + D + 129(n−1) + 13k`. Phase means the phase at T.
At phase 10, use the longer time if cell `b+2` and at least one of
`b+3,b+4` are high. Every entry has a [finite example](../../../Rule30/QueueVetoFast.lean)
with T = 0 and k = 0 for **all** n. Start with the given phase through
`b`. Put the example word at `b+1` low bit first with zeros beyond.

| Phase | D | Example |
|---:|---:|---:|
| 0 | 127 | `0x1d` |
| 3 | 137 | `0x43` |
| 5 | 135 | `0x7` |
| 10 | 130 | `0x1` |
| 10 | 143 | `0x3f` |
| 11 | 129 | `0x1d` |

## Why there is a limit

The [two consecutive zeros at b−7](../../../Rule30/QueueVetoDouble.lean)
finish in phase 12. Another 47 ticks determine 17 eastern bits at the
next station. Starting from these bits the [finite check](../../../Rule30/QueueVetoDelay.lean)
excludes a match for 68 further ticks even when every unknown boundary
bit is chosen independently. The [synchronization proof](../../canal/ancestry/README.md)
forces any eventual first match into phase 11. This gives the bound,
the 13-tick spacing and the induction through arbitrarily many stations.

The argument constrains a fixed receiver watching an intact line. It
does not show when a running cyclic tag computation can supply a signal,
or guarantee that every contact will propagate.

```sh
lake build Rule30.QueueVetoFast
python3 -m unittest discover -s tests -p test_queue_veto_speed.py
```
