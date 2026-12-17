# A true launch and its decoy on the same schedule

The [uniform installer](../uniform/README.md) gives a direct
comparison of equal-length halting and nonhalting inputs. On both,
the Binary clock accepts exactly the same start of a final command,
then exactly the same empty tape. Only the halting computation
visits those commands at those times.

| Tick | Unique parse on either orbit | Even parity | Odd parity |
| --- | --- | --- | --- |
| 7A − Q | Tape 0 at M | Genuine | Off path |
| 10A − Q | Empty at M+1 | Genuine | Off path |

The timing uses the same M, A and Q as the uniform installer.
On the odd branch the actual command M occurs at 13A − Q with
tape 10 and the source keeps running forever. The two earlier
parses are valid clock readings. Neither reading belongs to the
actual execution. Acceptance of these two parses alone would
give a false positive.

## The outgoing bit also participates in the address test

At the first tick in the table, moving coordinate zero carries
the result of the XOR chain. Its physical site is 746A + 31.
The bit is low on the halting run and high on the live run.
Flipping that one cell on a diagnostic copy has two effects.

* The stationary **01** verdict reverses for all time. A live run
  gains its first report at the expected date. A terminating run
  loses every report.
* In the original clock the edited copy accepts no parse at
  address M or later on either of the tabulated ticks, or at
  any genuine command time from M onward. This applies to
  every candidate tape.

Both cells just below the fixed high program header toggle every
tick. The first rank gap thus puts tap M strictly west of moving
site zero. Every address starting at M requires the same low M
bits of age, so all of their tests include this site. The
[rightmost difference](../../../Rule30/QueueVetoDecoyRank.lean) persists
on its moving ray.

The site belongs to the address band, east of the generated head.
Its intervention tests both mechanisms, but the physical XOR
calculation still runs in parallel with the source. There is no
general rule here for recognizing off-path parses.

```sh
lake build Rule30.QueueVetoDecoyVerdict
python3 -m research queue_veto_decoy
python3 -m unittest discover -s tests -p 'test_queue_veto_decoy.py'
```

The independent replay checks actual command times and then the
release site on the shortened sender. It uses all nonempty labels
through four bits, with and without the diagnostic, and checks
the stationary sensor through 15 ticks past the expected report.
The full trajectory and infinite claims are formal proofs.
