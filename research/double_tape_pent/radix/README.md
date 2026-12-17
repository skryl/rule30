# A quotient digit comes home on every pass

A division step writes its output west of the station, returns that
digit and its carry to three fixed sites, and consumes both in the
next addition. There is no bound on the number of stationary returns.
`Radix.Ready.reuse` and `Radix.execute` prove the recurrence on a single
Rule 30 orbit, including mixed multiplication and division steps.

## Stationary data

For each pass supply an input bit x, a direction, and a spacing
g = 4 + 4k for a natural k. The station holds a delayed bit a and
a carry c. The bit w = x XOR a XOR c is written at site −255−g.
In multiplication mode put z = x. In division mode put z = w.
The next stationary data are (z, majority(a,c,z)).

| Tick within the pass | Physical site | Observation |
|---:|---:|---|
| 0 | −2, 7, 27 | Delayed digit and carry |
| 533 | −248 | Start of the released packet |
| 546 | −256−2g | Complement of the supplied bit |
| 547+g | −255−g | New result digit |
| 677+g | −314−g | Start of the return packet |
| 6640+11g | −2, 7, 27 | New delayed digit and carry |

Write the three station bits as r,s,t. The delayed digit is
`r AND (NOT s OR t)`. The carry is `r AND (NOT s OR NOT t)`.
Their XOR needs only `r AND s`. The phases for (0,0), (1,0), (0,1)
and (1,1) are 0, 4, 3 and 1 respectively. Both directions use ten
receiving commands and equal time. No intermediate routing table
is needed.

## Arithmetic and persistence

Read an n-bit word X least significant bit first from the zero
register. The writes form Y. Let S be the sum of the final two
stationary bits after decoding.

* Multiplication gives 3X = Y + 2ⁿ S. Low r at that return means
  3X fits in n bits.
* Division gives 3Y = X + 2ⁿ S. Low r means X is divisible by 3.
  In that case Y is X/3. Otherwise Y is the 2-adic quotient modulo 2ⁿ.
  The word read back from the fixed station equals the remote writes.

`Ready.multiplication` and `Ready.division` relate the raw observations
to these identities at every prefix. For constant spacing the nth
return is at tick (6684 + 44k)n.

A one-site change to any quotient command changes the returned digit.
The remaining input is untouched. On an infinite division continuation
the decoded register sums are different at every later return, and
**at least one of every two subsequent output positions differs**.
`Radix.intervention` proves this on the finite encoding of any
ultimately periodic program. `Ready.reset_forever` proves the same
after clearing a nonzero stationary register by toggling only site −2.

## Two ways to observe the machine

`Radix.Repeats.built` computes a common finite patch interval and period
for an ultimately periodic stream. For t ticks through the preperiod
and one program period the patch plus western period bound is
46 + t + 2^(2t). `Radix.board_exact` uses this construction with all
upper input digits zero. The register may outlive those input digits.

For a finite list of passes, `Radix.Alarm.exact` instead uses the
fixed 64-site detector and a period-101 west exterior. At duration T,
the initial patch length is at most 25T + 2259. Division first hits
at T + 78 + 820 (20 + floor(T/4)) exactly for divisible inputs.
`Radix.Alarm.suppress` proves any single remote quotient edit in a
successful run prevents every hit.

```sh
lake build Rule30.DoubleTapePentRadixAlarmEdit
python3 -m unittest discover -s tests -p 'test_double_tape_pent_radix.py' -v
python3 -m research double_tape_pent_radix 9 --width 5
python3 -m research double_tape_pent_radix 9 --width 5 --reset 2
python3 -m research double_tape_pent_radix 3 --scan
python3 -m research double_tape_pent_radix 3 --edit 0 --scan
python3 -m research double_tape_pent_radix 3 --reset 1 --scan
```

The five-bit example changes from 3 to 27 after the stationary
reset. The two-bit example first fires at 2,770,286. Both edited
scans stayed quiet through that tick. Python builds a finite
prefix for replay, so it need not materialize the large periodic
encoding.

The number of returns is unlimited. The live storage is still a
two-bit register. The supplied direction and input streams are
independent of the result. Storing an entire computed word for
later use as an unbounded counter remains open.
