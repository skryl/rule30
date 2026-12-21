# Reading a second digit on the same five-rule queue

In the original Bobbin source a fixed 29-symbol suffix turns a population
of `25n+1` copies of `303` into `2n` copies of `303`. The write phase
returns to 4. The same queue then distinguishes zero and shows the
residue of `n` modulo 25, with no input after initialization.

## Encoding and observations

Each decimal digit `d` means a five-bit slot with its only high at
zero-based position `d`. Follow the slots by four low bits. The start
word has `375n+164` binary cells. Here are the two suffixes in digits.

```
C = 33120342231331133123340203342
D = 134112340234040140134013401401340144

start     (303)^(25n+1) C       phase 4
sweep 20  (303)^(2n) D          phase 4
```

At sweep 20 the digits give the phases of successive highs on the
actual queue. Their low spacings can differ from the initial slot
encoding. One sweep processes exactly the bits present at its start.
Its command duration varies. Subsequent readouts use zero-based
positions of **raw bits** at these sweep boundaries.

| Sweep | Positions | Meaning |
| --- | --- | --- |
| 21 | 2 | High exactly when `n = 0` |
| 23 | 2, 3, 7 | First three bits of a seven-bit code |
| 24 | 3, 7, 8, 13 | Last four bits of the same code |

Two runs have the same seven-bit code exactly when their quotients
agree modulo 25. For example `n = 0` and `n = 25` both display
`0010100` while their sweep 21 test differs. The code is tabulated
as `CODE` in the replay. Alternatively the write phases at sweeps 21
and 22 already give a pair of base-five digits. For phases `a, b`
read `r = -a mod 5` and `s = 3(b - [1,2,4,1,0][r]) mod 5`.
Then `n mod 25 = 5s+r`.

## What the proof checks

* [FiveCompact](../../../Rule30/BobbinLogicReturnCyclerFiveCompact.lean)
  checks that 25 bulk units become two and leave the entire write
  history `43043111144104410433` unchanged. The last unit together
  with C advances that history by one sweep and produces D. Joining
  those equations proves the trajectory for every natural `n`.
  `boundary` and `zero` refer to the original binary source.
* [FiveCompactRead](../../../Rule30/BobbinLogicReturnCyclerFiveCompactRead.lean)
  uses order dividing 25 on histories of length two to reduce the
  phase calculation to 25 residues. `readout` proves the formula.
* [FiveCompactWindow](../../../Rule30/BobbinLogicReturnCyclerFiveCompactWindow.lean)
  checks the raw bit windows for the three smallest inputs. For
  `n ≥ 3`, six surviving units supply enough bits for both windows
  regardless of the suffix. `visible` and `separates` verify the
  table and the two-way correspondence.

The low digit of the **input** is fixed to one. The newly visible
digit comes from the quotient. The suffix changed from C to D.
Regenerating control for repeated operations is open. These are
observations at source queue boundaries. A stationary Rule 30 halt
detector would require an additional physical construction.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_compact
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_compact
lake build Rule30.BobbinLogicReturnCyclerFiveCompactWindow
```
