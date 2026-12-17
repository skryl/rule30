# A live choice between increment and decrement

A physical X zero test can send the same binary Y register in opposite
directions. Every pair of choices from **increment, hold, decrement**
has the same timing and the same Y layout. The zero result is one
actual cell. Changing that cell switches the selected operation while
preserving all the opening Y digits.

[SignedRelay.source](../../../Rule30/DoubleRelaySignedSource.lean) interprets
this as a fragment of any two-counter program. Start at DECJZ X.
On either exit, independently, execute INC Y, execute DECJZ Y or
return immediately. The sampled results and physical branch cells
give the successor label and both natural balances.

## Five ticks per binary digit

| Incoming movement | Six-cell packet | Written digit | Outgoing movement |
|---|---|---|---|
| Decrement | 22 | 1−d | Decrement if d = 0, else hold |
| Hold | 12 | d | Hold |
| Increment | 44 | 1−d | Increment if d = 1, else hold |

The packet starts at site S with the low bit at S. The ten sites
immediately to its west contain the integer `182+512d`, again low
bit first. The data bit at S−1 is the only variable cell of this
word. At tick 4 the same moving ray at S+3 holds its updated value.
At tick 5 the next packet starts at S−5.

[advance and reverse](../../../Rule30/DoubleRelaySigned.lean) certify the local
transfer for arbitrary eastern continuations. An edit of the data cell
when a digit opens also preserves the entire waiting tape.
[Armed.run](../../../Rule30/DoubleRelaySignedBank.lean) gives the exact signed
balance for every width k, with the three moves valued −1, 0 and 1.

```text
opening + incoming = raw closing + 2^k · outgoing
```

Digits are visited from least to most significant. The underflow
flag selects zero as the natural result of decrement on an empty
bank. An increment needs room for one unit. Every natural input has
a suitable finite width.

## The decision cell

After k X digits the raw zero result is at tick `5k`, site
`S−5k+1`. The next twelve sites west of the packet contain one of
these nine 12-bit words.

| If X is zero | If positive, decrement | If positive, hold | If positive, increment |
|---|---:|---:|---:|
| Decrement | 169 | 552 | 19 |
| Hold | 69 | 1495 | 339 |
| Increment | 51 | 360 | 1043 |

Seven ticks later at S−5k−5 the chosen packet enters Y. The
[branch proof](../../../Rule30/DoubleRelaySignedBranch.lean) covers both
ordinary operation and reversal of only the decision cell. The
entire remaining tape is the same in both cases.

For example, choose increment on zero and decrement on positive.
With Y = 31, toggling the answer exchanges the results 32 and 30.
The theorem `directions` allows any X below 2ᵏ and Y with Y+1 below
2ˡ. It measures both opening registers from actual cell samples.

## A stationary alarm on both trajectories

The [alarm proof](../../../Rule30/DoubleRelaySignedAlarm.lean) uses a final
two-tick query, the [receiver](../../../Rule30/TwoFiveReceiver.lean) and
the fixed 137-cell detector. The alarm fires exactly when the chosen
operation is DECJZ Y and Y is zero. `pulse` covers all ticks.
`editedPulse` gives the corresponding law after the intervention
with the same date and the opposite choice. The alarm implements
the Y underflow predicate. Source labels for arbitrary exits are
decoded separately.

With k = l = 6 and X = Y = 0, the compact replay gives the
following observations for the default direction pair.

| Run | X test at tick 30, site 1588 | Y operation | Natural Y | Detector hits |
|---|---:|---|---:|---|
| Ordinary | 1 | Increment | 1 | none |
| One-cell reversal | 0 | Decrement | 0 | 3423 |

The Lean time bound uses `h=ceil((5(k+l)+9)/13)`, `n=h+113`,
`S=6·2049n+7h−3` and date `13·2049n+4`. The Python replay checks
the quiet strip on a shorter installation. Both encoders use an
alternating western exterior and blank space past the incoming
packet. The future Y request never enters the input compiler.

The construction covers a finite fragment. The written words are
read at staggered times. Restoring them to the input layout for
arbitrary further instructions remains open.

## Replay

```sh
lake build Rule30.DoubleRelaySignedAlarm
python3 -m unittest discover -s tests -p test_double_relay_signed.py -v
python3 -m research double_relay_signed 0 0 --k 6 --l 6
python3 -m research double_relay_signed 0 0 --k 6 --l 6 --flip
python3 -m research double_relay_signed 3 31 --zero down --nonzero up
```

The tests include all nine direction pairs, both branch values,
individual digit reversals, 75-bit carries, and independent
absolute-site sampling. All Lean names are under
`Rule30.Two.SignedRelay`.
