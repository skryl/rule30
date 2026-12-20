# Adding one and reading a five-way branch

The five-appendant source now has a base-five adding machine in its
action on cursor histories. The same calculation gives an explicit
source program with one unbounded input n and any fixed table f of
five replies. Its tape emits both the low digit (in a permuted order)
and the appendant selected by f. The operation happens in the source
itself. Autonomous regeneration of its program and a physical Rule 30
halt signal are separate questions.

## Reproduce the branch

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_odometer --table 20341 --start 10
python -m unittest tests.python.bobbin.test_bobbin_logic_return_odometer
lake build Rule30.BobbinLogicReturnOdometerRead Rule30.BobbinLogicReturnOdometerPair
```

The same header and terminal program work for all n. Only the count of
identical input blocks changes. The [replay](bobbin_logic_return_odometer.py)
executes every binary appendant through both reported commands. Command
numbers count ticks from zero.

| n | Binary input length | First command | First rule | Next observed command | Rule selected by f | Appendant |
|---:|---:|---:|---:|---:|---:|:---|
| 10 | 84,685 | 1,759,735 | 0 | 1,760,007 | 2 | `01000` |
| 11 | 84,810 | 1,762,187 | 2 | 1,762,485 | 0 | `10000` |
| 12 | 84,935 | 1,764,639 | 4 | 1,764,943 | 3 | `0` |
| 13 | 85,060 | 1,767,091 | 1 | 1,767,424 | 4 | `00110` |
| 14 | 85,185 | 1,769,543 | 3 | 1,769,896 | 1 | `00100` |

## What gets added

A [FIFO](../../forward_loom_bobbin/fifo/README.md) word lists the
residues modulo five of the high bits. Each residue in a cursor history
gives the phase entering a segment on one sweep. Feed the same word
`U = 2301230` to any one of five histories of length 29.

```text
input history                         exit history    final descendants
S0 = 00122024441114444332430144220       S1                 empty
S1 = 21121024441114444332430144220       S2                 empty
S2 = 43223132441414444334430144220       S3                 empty
S3 = 13424134441044444340031144220       S4                 empty
S4 = 30421444441401444302122124220       S0                   U
```

The fifth row gives the carry with exactly the same encoding. Join k
histories in time, least significant digit first, and supply n copies
of U side by side. An input address x below 5^k gives the address
(x+n) mod 5^k and exactly floor((x+n)/5^k) surviving copies of U.
The [addition proof](../../../Rule30/BobbinLogicReturnOdometer.lean)
works for all k, x and n in that range. The
[order proof](../../../Rule30/BobbinLogicReturnOdometerCode.lean)
gives minimal period 5^k for the induced permutation. It takes just
two residues `01` to do this after moving the common suffix `4220`
of each history to its start. The
[two-residue proof](../../../Rule30/BobbinLogicReturnOdometerPair.lean)
allows each digit an independent even number of preceding idle
sweeps. All these statements require supplied histories.

## Generating histories on the actual source

Two constructions close the sweep boundaries explicitly.

* For any table of 5^k outputs, the
  [probe](../../../Rule30/BobbinLogicReturnOdometerProbe.lean)
  and [source](../../../Rule30/BobbinLogicReturnOdometerSource.lean)
  proofs give a fixed word positioned after i of 5^k copies of U.
  Moving that word selects the address without changing the tape
  length. The high at sweep 29k+2 appends exactly the table entry's
  rule. This general existence proof has no small size guarantee.
* The [five-way program](../../../Rule30/BobbinLogicReturnOdometerCut.lean)
  instead uses n copies of `A = 1132233044002112243344100` between
  two fixed words. The last 28 phases of S0 map A to U and leave
  those phases unchanged. One more sweep at phase zero maps five U
  back to A. For n = 5m+i the first 29 sweeps therefore leave m
  complete A blocks, the first 5i residues of A and a bounded
  program response. The cursor is 2i mod 5. The
  [binary theorem](../../../Rule30/BobbinLogicReturnOdometerRead.lean)
  shows that the high at sweep 30 emits rule 2i mod 5. After at
  most two low bits at the start of sweep 31, a high emits rule f(i).

The quotient is present at sweep 29. A cyclic interpreter would still
need a continuation that keeps using the quotient and reproduces its
control without budgeting the number of steps in advance.
