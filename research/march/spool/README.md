# A fixed alarm after queue feedback

The [moving FIFO](../../moving_reel/march_fifo/README.md) computes on two stored bits.
A 26-tick adapter now feeds its ordinary head read into the
[Vault alarm](../vault_alarm/README.md). Watch for `010` in three consecutive
samples at **cell zero** from startup. The observer never moves or
selects a tick.

Let the two initial bits be `u[0]` and `u[1]`. For a sequence of n
two-input gates, the physical execution implements

```text
u[k+2] = gate[k](u[k], u[k+1])
```

After n updates the queue holds `u[n], u[n+1]`. Choose the alarm
polarity s at installation. The first pulse ends at tick
`10010(n+1)+47` if `u[n] ≠ s`. Otherwise the column stays silent forever.
The alarm reads the **head**. The last gate's output is the tail.
To read that result as the head, include one more update.

Each table is indexed by `2*head+tail`. The two inputs are literal
initial cells `D+12` and `D+11` with `L=5n+5` and `D=1001L+17`. For
any fixed program and polarity, the rest of the row is common to all
four initial states. Before site `156L+17` the row is
`Flare.bit (235+j)`, with period 143. From `D+24` on it is blank.

## Where the decision comes from

The last read emits the actual head at offset 12 with twelve zeros
immediately to its west. No other bit to the east needs to be known.
One of two adapters converts it to the standard register word
`0x12d2` for low or `0x17d2` for high. A common release follows.

| Polarity | West | Arm | Low |
|---|---|---|---|
| Pass | 3543e74 | 1196 | 838102 |
| Invert | 3543eb4 | 11b6 | 838002 |

There is a causal check across arbitrarily many feedback rounds.
Run AND from 11 or OR from 00. Select either of the two operand
emissions in any round r with `r+2 ≤ n`. Two **ordinary initial rows**
are constructed by [backward repair](../../../Rule30/MarchSpoolFit.lean).

* Both have the same fixed exteriors and the same initial data. The
  second has a different finite western preparation. Every earlier
  station agrees from the moving origin eastward.
* At the selected tick the two entire rows differ only at the
  emitted operand. In the following rounds the changed value feeds
  back through the queue. By round r+2 both slots have switched.
* The final verdicts are opposite. In either polarity, one run gives
  an exact first pulse and the other stays silent forever.

A separate **diagnostic** changes that one cell at the chosen tick in
the first execution. Its complete detector trace, including the
unmodified prefix, is proved equal to the trace from the second
ordinary initial row. The two-row experiment changes the western
preparation. Only the diagnostic imposes a change during execution.

## Scope and verification

[Alarm](../../../Rule30/MarchSpoolAlarm.lean) proves the equivalence with a
literal reading. [Board](../../../Rule30/MarchSpoolBoard.lean) proves the
exteriors and [Result](../../../Rule30/MarchSpoolResult.lean) proves the
causal comparison. [Replay](march_spool.py) constructs both rows
and compares them with the edited run. For three updates the pulse
on the positive branch first ends at tick 40,087. Finite replays
only check silence over their test windows.

```sh
lake build Rule30.MarchSpoolResult
make orbit_fast
python3 -m unittest discover -s tests -p test_march_spool.py
```

The gate sequence and the number of rounds are chosen before startup.
The listener runs continuously and has no deadline. These proofs
still need a runtime trigger from a queue of unbounded size for
the general halting problem.
