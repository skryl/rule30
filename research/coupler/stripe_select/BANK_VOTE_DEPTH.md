# Self-timed reads and rewrites at unbounded depths

The [returning two-output gate](BANK_VOTE.md) also launches
west-moving scans into the memory it generates. A single moving
word marks every launch. A pair of cells marks the first arrival.
The delay and the address are unbounded on one finite seed.
The operation reads the selected cell, combines it with a real
output from the previous gate and writes back at **the same
moving address**.

The starting row is zero except for the 32 bits of `0xde2d3d3b`
at sites 0 through 31, low bit first. This is the original gate
with all three inputs high. All results below use ordinary
Rule 30. No cell is changed by the reader.

## Following one scan

At each positive tick S check for this word at S + 3 through S + 31
in increasing physical order.

```text
11100101111001011010001111011
```

This is one test on 29 cells. Matches occur exactly at positive
multiples of 4096. Tick zero initializes the circuit. At that
time the original western half-line is entirely blank.

At a match let p be the cell at S + 1. This is an actual output
from tick S − 2048 + 15, returned by the previous round. It
alternates at successive matches, starting with zero. In the same
round it controls the receiver's local toggle. In the scan below
ray j at elapsed tick v means physical site S + j − v at tick S + v.

1. From elapsed tick one, watch rays 0 and 1. Let k be the first
   time the pair differs from 11. This always happens and k ≥ 2.
   The low indicator of ray 1 at that time is a bit a.
2. Ray 3 holds p XOR (v mod 2) from v = 2 through v = k.
   At k, ray −1 contains the selected old bit XOR (k mod 2).
3. At k + 3, ray 5 holds old XOR p XOR a and ray 7 holds a.
   When a is zero the operation is finished. When a is one,
   ray 7 at the next tick holds old XOR p. Thus the completed
   operation preserves the bit on one launch and inverts it
   on the next, at the respective addresses selected by the scans.

The pair test and fixed additional delays require no countdown
from a supplied depth. Different launches follow separate parallel
paths and can overlap. The mathematical description does not give
a single mobile reader following every concurrent scan.

## Location and operation

Measure depth west from the east-moving origin, so a cell at depth
D at tick t is the physical cell at t − D. At a launch the nearest
high cell at positive depth is the marker. Its depth is
d = 2k − a. The payload is the cell at depth D = 2k + 1.

The marker and the following data travel two places per tick
relative to the scan. The marker causes the first pair failure.
The next one or two bits invert every tick until arrival. For an
odd d the cell at depth 2k supplies a second bit c. Put
u = old XOR (k mod 2), w = c XOR (k mod 2) and
b = p XOR (k mod 2). On this branch ray 3 at k + 2 is already
a controlled update of the payload.

```text
u XOR (b AND NOT w)
```

The aligned cells are literal sites of the same right-moving
memory slot throughout the read and write.

| Elapsed tick | Ray | Depth |
|---|---|---|
| k | −1 | 2k + 1 |
| k + 2 | 3 | 2k + 1 |
| k + 3 | 5 | 2k + 1 |
| k + 4 | 7 | 2k + 1 |

The [local calculation](../../../Rule30/CouplerStripeSelectBankVoteDepthLogic.lean)
proves the update through k + 3. The [last correction](../../../Rule30/CouplerStripeSelectBankVoteDepthAlign.lean)
uses the vacancy of ray 7 on the corresponding blank reference
path, directly checked even for the short cases used by the high
seed.

## Infinite recurrence

[The main theorem](../../../Rule30/CouplerStripeSelectBankVoteDepthResult.lean)
gives the following quantifiers. Fix either the seed above or
its variant with initial site 1 low. Write P = 8192 × 2^m.

- For every bound there exist m, a delay k greater than the bound,
  a marker parity and a fixed feedback polarity.
- For every n ≥ 0, the match at P + 4Pn reaches that same delay,
  parity and address. On the high seed it physically inverts the
  selected bit each time. On the low seed this subsequence
  preserves the bit.
- The corrected result supplies the next read on that subsequence
  up to the single fixed polarity. The proof also covers either
  value at that address with the same strict eastern continuation.
  These are causal statements about the carrying path.
- The entire subsequence remains valid with arbitrary initial
  data at or west of that slot. In particular **one extra literal
  input** there switches every read and write on the subsequence.
  These are separate finite input rows.

The proof uses the 8192-tick return of the eastern block. Each
doubling extends the restored region by at least one cell. At all
positive launch times a high marker exists because the initial
high at site zero keeps spreading west over blanks. Thus some
marks have arbitrarily large delays. For a chosen mark the
strict eastern continuation of its payload repeats after four
periods. The right-moving update is XOR with a function of two
eastern neighbors. This gives a fixed transport polarity for
both possible payloads. In the first numerical examples the
inversion is undone before the next selected read. The theorem
allows either polarity.

The subsequences describe recurring behavior. The orbit and
the local tests use no rank parameter. A deep input can affect
the choice of addresses farther west. This does not establish
independent programming of an entire array. The eastern
controller still receives no instruction from the western
measurement. The observation of unboundedly many addresses
does not establish universal computation.

## Checks

[Launches](../../../Rule30/CouplerStripeSelectBankVoteDepthTag.lean),
[the first encounter](../../../Rule30/CouplerStripeSelectBankVoteDepthScan.lean),
[every start on the high seed](../../../Rule30/CouplerStripeSelectBankVoteDepthPulse.lean)
and [feedback](../../../Rule30/CouplerStripeSelectBankVoteDepthRepeat.lean)
are proved in Lean. The [independent replay](coupler_stripe_select_bank_vote_depth.py)
looks for the word at every tick and tests the pair before checking
the depth against the launch row. Its optional input is an initial
bit. It makes no later edits.

```sh
lake build Rule30.CouplerStripeSelectBankVoteDepthResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth --rank 1 --visits 3
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_depth
```
