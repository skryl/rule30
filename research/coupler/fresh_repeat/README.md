# Repeating deep reads and writes on one orbit

The [raw loader](../fresh/README.md) can now run again on its own
output, including the eastern data left by every previous operation.
Each new read can distinguish records agreeing through an arbitrarily
long prefix. Its result becomes an active two-bit operand and then
part of the next three-bit record.

There are two different input guarantees.

* **Any finite number of turns** works between blank backgrounds.
  The initial right patch is the same [Triple](../../moving_reel/march_triple/README.md)
  installation throughout, even as the schedule is extended.
* **An infinite sequence** has one ordinary initial row with blank
  right exterior. Its entire western side can carry information.
  Eventual periodicity of that side is unproved.

The installer selects the desired sample values and the histories that
supply them. The physical comparisons and writes run on Rule 30 alone.
An open problem is how a running program could select the next deep
read on its own from a fixed periodic exterior.

## One turn

At tick `T` an active Triple begins at `−S`. Initially `T=130, S=65`.
Request a minimum age `k` and agreement width `w`.

1. Among ages `k,…,k+2^w` of the current record there are two different
   ages agreeing through `w` cells. This holds even with arbitrary old
   data east of the record. They must eventually give different raw
   bits at the site immediately west of the cut.
2. The two possible preparations generate the same logical Triple at
   every hold and share the entire western half at their aligned cuts.
   Their site −1 samples agree at every earlier tick. The first
   differing sample comes after a common delay `t > w`. Either value
   is available by choosing one of these ages `n`.
3. After `n` holds the sampling site is `−S−26n−1`. The sample is at
   tick `T+52n+t`. The ordinary [Duo](../../moving_reel/march_duo/README.md) pair
   begins 59 sites west of the sample 78 ticks later. The new Triple
   begins 161 sites west of the sample 241 ticks later.
4. Repeat from `T+52n+t+241, S+26n+162`. For mode `c`, control bit
   `d`, command bit `e` and sample `b`, the two words contain

```text
Duo    (b XOR (c AND d), d XOR c)
Triple (e, NOT (d XOR c), NOT (b XOR (c AND d)))
```

An alternative age is an actual second Rule 30 history. The proof
compares one turn at a time. It does not require the alternative to
continue with the same later schedule.

## Why the reads compose

The next preparation only needs to change sites strictly west of the
new Triple. Solving backwards for those cells changes the original row
strictly west of `−S−T` at the current stage. All samples and checked
words from earlier turns stay in their original light cones. This
also preserves the comparison test with the other age, by using the
updated western half in both branches.

With each turn, the protected prefix grows by at least 403 cells.
Every initial site therefore stabilizes. The limit row realizes the
infinite schedule, and truncating the west at any completed turn
preserves every earlier check. The finite compiler only needs the
requested prefix. Its search compares actual records and raw traces,
using the termination argument from the [age proof](../archive/README.md).

## Verification

| Lean module | Result |
| --- | --- |
| [Pool](../../../Rule30/CouplerFreshPool.lean) | Age separation after arbitrary preceding writes |
| [Read](../../../Rule30/CouplerFreshRead.lean), [Cut](../../../Rule30/CouplerFreshCut.lean) | Two histories, a common reader and exact writes |
| [Line](../../../Rule30/CouplerFreshLine.lean) | A new turn preserves earlier samples. `Hit.other` supplies the alternative history |
| [Stream](../../../Rule30/CouplerFreshStream.lean) | Nested preparations and the limiting initial row |
| [Repeat](../../../Rule30/CouplerFreshRepeat.lean) | `bounded`, `forever`, exterior bounds and physical outputs |

For one independent AVX-512 replay the desired sample sequence was
`10010101`, starting with Triple `010`. The eight achieved agreement
depths were 80, 78, 100, 126, 164, 190, 200 and 238. The initial finite
patch covered sites −12,539 through 49. On a single unedited run the
last Triple was `111` at tick 9,826 and site −2,713.

```sh
lake build Rule30.CouplerFreshRepeat
python3 -m unittest discover -s tests -p test_coupler_fresh_repeat.py
python3 - <<'PY'
from research.coupler.fresh_repeat.coupler_fresh_repeat import Op, compile_stream, replay
initial = (0, 1, 0)
ops = [Op(50+25*i, 0, i%2, i//2%2, i//4, int(v)) for i, v in enumerate("10010101")]
row, entries = compile_stream(initial, ops)
print([x.common for x in entries], replay(row, entries, initial))
PY
```
