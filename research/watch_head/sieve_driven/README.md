# A generated first mark survives four earlier contacts

Run the two-phase [four-tick Queue](../../compass_queue/fast/README.md) that appends
1 then 0. Only a one at phase 1 is marked. Use the same stationary
[Sieve](../sieve/README.md) detector as in the copy experiment.
Look for **111100010111010101001000000 at sites 7 through 33 on every
ordinary tick**. The row runs without intervention.

For blank, 0 and 1 the 61-site installation uses common sites 1–45,
the usual period-155 left exterior and a blank right exterior.
Sites 1–26 contain 0x2bf1de4 and 27–45 contain 0x7c980, lowest site
first. The moving frame retains tap 4 at site 46 and the program
header at 56. The moving observer verifies the computation separately.

* All three rows show 10100 at sites 22–26 at ticks 16 and 18.
  Neither contact qualifies. Both occur before the first write on 1.
* On 1 the unmarked command writes the new one at tick 196.
  Its cell is at site 242. The new launch is the first mark.
  Two more contacts at 2,756 and 2,758 are rejected.
  The first complete alarm occurs at tick **3,036**.
* On blank and 0 there is no marked one and no alarm, ever.

## The input site

At phase four of a later round the receiver has an input at site 33.
A check of the surrounding bits leaves this site free.
An input of zero gives a first report 12 or 32 ticks later.
An input of one excludes every future report even for arbitrary
higher bits above site 459. This check uses a fixed finite cone.
It verifies the result under both possible inputs, including the
transition to the closed silent set within 426 ticks on the high
branch. Only the original 27-site literal needs to be observed.

| History | Tick at site 33 | Value there | Delay if set low | Actual outcome |
| --- | --- | --- | --- | --- |
| Blank | 1,964 | 1 | 12 | Silent forever |
| 0 | 944 | 1 | 32 | Silent forever |
| 1 | 3,024 | 0 | 12 | First report at 3,036 |
| 1 with separate write-site edit | 3,984 | 1 | 12 | Silent forever |

The last row changes only site 242 at tick 196. This diagnostic
reverses both the later pin and the verdict. The site-33 comparisons
are also diagnostics. No pin times or round numbers occur in the
initial patch, and the receiver never edits its own row.

## Unlimited return histories

The twenty-tick cycle allows an ordinary miss or a trip whose sites
27–31 at phase 16 read 10001. Such a trip produces a second 10100
two ticks later. Both are rejected and the receiver returns at
phase 20, with the upper word changed by the actual excursion.
The proof composes these cases in any order and for any number of
rounds. If every round returns, the alarm stays silent forever.

The deterministic machine theorem requires that the first round outside
these two return cases, if any, has an armed site-33 prefix at phase
four. Under this hypothesis the stationary alarm is equivalent to
the machine reaching that round with site 33 low.
The hypothesis holds on the three ordinary inputs. General cyclic tag
tables would still require a proof that the first such round and its
value encode exactly the source mark. The unbounded composition
theorem does not provide a family of arbitrarily late first marks.

## Verification

```sh
lake build Rule30.WatchHeadSieveTransmit
make orbit_fast
python3 -m research watch_head_sieve_driven --diagnostic
python3 -m unittest discover -s tests -p test_watch_head_sieve_driven.py -v
```

The scalar and native replays are finite checks. The unbounded results
are kernel proofs in `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve`.

| Result | Lean modules |
| --- | --- |
| Returning contacts and arbitrary histories | [Restore](../../../Rule30/WatchHeadSieveRestore.lean), [History](../../../Rule30/WatchHeadSieveHistory.lean) |
| Independent pin and exact machine | [Switch](../../../Rule30/WatchHeadSieveSwitch.lean), [Pass](../../../Rule30/WatchHeadSievePass.lean), [Machine](../../../Rule30/WatchHeadSieveMachine.lean) |
| Generated mark, three ordinary verdicts and diagnostics | [Queue](../../../Rule30/WatchHeadSieveQueue.lean), [Driven](../../../Rule30/WatchHeadSieveDriven.lean), [Transmit](../../../Rule30/WatchHeadSieveTransmit.lean) |
