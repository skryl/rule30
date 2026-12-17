# Repeated 0110 writes at one stationary site

A generated one reaches the head and writes the [Siren](../../compass/siren/README.md)
flag **0110** on four consecutive Rule 30 cells. Both ones in that
flag later reach the head. Each writes another 0110 on the same four
cells. This repeats forever on one unedited orbit.

The [Horn](../scan_horn/README.md) detector fires once per flag emission
and never otherwise. An ordinary input on the same western control
continues writing eight-bit words forever, with no alarms.

## A concrete run

Use the original marked program `(1, 01, ε, 01)`, marking phase 2.
The two inputs are `b1` followed by 4p zeros. Only the first bit b
varies at fixed p. The [Siren compiler](../../../Rule30/CompassSirenCode.lean)
turns ordinary bits into `b000` and the marked operation into `0110`.
For p = 0 and b = 1 the following table shows every nonempty output
through compiled pop 22, numbering from zero.

| Pop | Physical write tick | Complete appendant | Detector tick |
|---:|---:|:---|---:|
| 0 | 36,861 | 1000 | |
| 4 | 380,897 | 00001000 | |
| 8 | 724,933 | 0110 | 738,172 |
| 16 | 1,413,005 | 1000 | |
| 21 | 1,843,050 | 0110 | 1,856,289 |
| 22 | 1,929,059 | 0110 | 1,942,298 |

The first append waits behind the remaining original bits. The second
append is already present when the first one reaches the head. After
the first flag is written the older `00001000` is read before the flag.
Its high bit is the source of the new `1000` at pop 16.
The first flag reaches the head at pop 20. Pops 21 and 22 consume
its two highs.

[The raw replay](cyclic_scan_horn_siren.py) checked 1,946,394 consecutive
sensor readings for each row below. Each intervention changes just one
cell, site +7, at the start of the indicated pop.

| Input | Diagnostic edit | Pops writing 00001000 | Pops writing 0110 |
|:---|:---|:---|:---|
| 11 | none | 4 | 8, 21, 22 |
| 01 | none | 4, 12, 20 | none |
| 11 | pop 8 | 4, 12, 20 | none |
| 11 | pop 21 | 4 | 8 |

[Ready.single and Ready.afterCut](../../../Rule30/CyclicScanHornSirenCut.lean)
prove that the same edit at *any* flag-generating head switches the
remaining orbit to the ordinary output stream, preserving earlier
alarms. This changes the live register to the other branch. It does
not model changing an isolated bit of a fully stored unbounded queue.

## Exact physical observations

Each compiled pop uses seven [Nine](../../../Rule30/HiddenTileHollyNineProgram.lean)
returns and lasts 86,009 ticks. At the start of pop k the head at
site +7 is active low. The first three instructions are the same on
every pop. At offset 36,861, [Ready.pop](../../../Rule30/CyclicScanHornSirenWrite.lean)
gives the following output format.

* Site +5 is high exactly when nothing is appended.
* On a live emission read sites +6, +3, +4, +2. If +0 is high,
  continue with +0, −7, −6, −5. In particular `00001000` is a complete
  eight-bit append. Its leading four zeros are retained.
* Sites +2 through +5, in increasing order, contain `0110` exactly
  on flag writes. Sites +3 and +4 are high together exactly then.

Two fixed instructions follow emission. At offset 50,100 the stationary
4,580-site detector and the 4,096-tick pattern on column −869 both
match precisely when this pop writes adjacent ones.
[Ready.alarm](../../../Rule30/CyclicScanHornSirenAlarm.lean) excludes all other
start times. In particular a high head emitting ordinary data is quiet.
The detector tests all times without a pop clock.

The final two instructions transfer the retained bit to the next
read. The [link table](../../../Rule30/CyclicScanHornSirenKeys.lean) works
for all 25 pairs of command types. The [western program](../../../Rule30/CyclicScanHornSirenBoard.lean)
uses p and the pop index, independently of b. A finite prefix leads
to a 56-instruction cycle. For each p the same periodic exteriors serve
both inputs. No external controller updates any site.

## Growth and scope

[The original marked simulation](../../../Rule30/CyclicScanHornSirenSimulation.lean)
takes 344,036 ticks per original bit. When b = 1 the first flag
is generated at compiled pop \(4N\), where \(N=4p+2\). Its detector
tick is \(86{,}009\cdot4N+50{,}100\). The source tape contains adjacent
ones at every subsequent pop. The detector reports the individual
writes, so it stays quiet between them.

At group \(j=N+5+r\), the [full compiled source](../../../Rule30/CyclicScanHornSirenBlocks.lean)
contains exactly \(r+3\) flags. The two new flags join behind \(r+2\)
older ones. [Front and generations](../../../Rule30/CyclicScanHornSirenGeneration.lean)
put both new flags at the physical head in order at groups \(j+r+3\)
and \(j+r+4\). Both cause fresh writes there. Each complete pass doubles
the source train.

This correspondence uses a finite physical register. The source proof
counts identical waiting copies. Their multiplicity is not independently
readable or editable in the register. The initial delay enters the
western instructions. This remains a restricted input family.

## Reproduce

```sh
make orbit_fast preload_fast
python3 -B -m research cyclic_scan_horn_siren 0 1 --pops 23
python3 -B -m research cyclic_scan_horn_siren 0 1 --pops 23 --cut 21
python3 -B -m unittest discover -s tests -p test_cyclic_scan_horn_siren.py
lake build Rule30.CyclicScanHornSirenBoard
```
