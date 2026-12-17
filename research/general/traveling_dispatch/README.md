# A moving address writes an option before the read

The previous answer reaches the next record as its address **A**.
Rule 30 clears a slot, writes **B = A OR D** into it, then uses
the address to choose between B and the complement of the neighboring
cell G. The answer becomes the address for the next record.

All three cells A, B and G are present together in an ordinary row.
At that instant a comparison can change B and G independently.
Changing the addressed option reverses the answer. Changing the
other one leaves it alone. All remaining records still work in either
copy.

## Follow one write

Start the first address at site 177. The rest of the initial row is
independent of its value. Try address 0 and the command string 111.

| Tick | Cells in the unmodified run |
| ---: | --- |
| 687 | Address 0 at site 34, data 1 at site −7 |
| 1,857 | The two registers at −307 and −273 hold 0 and 1 |
| 1,917 | Sites −322, −321 and −320 read 001 |
| 1,918 | Site −321 now holds 1. The address at −312 is 0, so the new bit is selected |
| 3,027 | The selected 1 at −580 is the next address |
| 4,258 | Address 1 at −926 selects the complement of G at −936 |
| 5,367 | Site −1,194 carries 0 into the next record |

Changing only site −321 at tick 1,918 changes the three successive
answers from 101 to 010. Changing only site −322 leaves them at 101.

```sh
python -m research front_dispatch 111 --address 0
python -m research front_dispatch 111 --address 0 --edit 0 0 1
python -m research front_dispatch 111 --address 0 --edit 0 1 0
python -m research front_dispatch --check
```

The three arguments to `--edit` are the zero-based record number and
the replacement values of B and G. Leave out this option to see the
ordinary trajectory. [The browser helper](../../../docs/front_dispatch.mjs)
provides `dispatchSeed(commands, address)` for the same unedited rows.

## The invariant

At tick `t = 687 + 2340n`, put `x = −614n`. A is at x+34 and D at x−7.
After 1,170 ticks the two registers hold `A OR NOT D` and `A OR D`.
At t+1,230 the three cells starting at x−322 are 0, 0, A OR D.
The local rule writes B at x−321 in the very next tick.

| At t+1,231 | G | B | A |
| --- | ---: | ---: | ---: |
| Site | x−322 | x−321 | x−312 |

At t+2,340, site x−580 holds B when A is zero and NOT G when A is
one. This is exactly the new address site. In command digit c, D is
the low bit and G is the complement of the high bit.

| Digit | D | G | Next address |
| ---: | ---: | ---: | --- |
| 0 | 0 | 1 | Clear |
| 1 | 1 | 1 | Invert |
| 2 | 0 | 0 | Hold |
| 3 | 1 | 0 | Set |

## Proof

Import [DispatchPeriod](../../../Rule30/DispatchPeriod.lean) and use
`Rule30.Rotor.Front.Pair.Dispatch`.

* [DispatchRun](../../../Rule30/DispatchRun.lean) proves `orbit` at every
  stage. [DispatchRead](../../../Rule30/DispatchRead.lean) proves `feedback`,
  `selective`, `resume` and `reads`. A comparison at any stage
  can independently replace both cells and continue through any
  number of subsequent operations.
* [DispatchSupply](../../../Rule30/DispatchSupply.lean) reconstructs the two
  timelines at the boundary of every unused record. The proof works
  for arbitrary command streams. The same material serves both
  addresses, including all four choices at a comparison.
* For N records, `patch`, `replay`, `record` and `compare_replay`
  permit fixed blank backgrounds with the initial patch inside
  [−688 − 2954N, 762]. For an ultimately periodic stream,
  `common` gives a single infinite orbit on periodic exteriors.
  The left period can depend on the program.
* [DispatchBuild](../../../Rule30/DispatchBuild.lean) expands compact search
  hints into ordinary lists of trials. [PairCheck](../../../Rule30/PairCheck.lean)
  checks each inclusion by kernel reduction. The independent command
  `python -m research front_dispatch_certificate` replays all 28 paths.

The command inputs D and G are prepared before the run. The address
and the write to B come from the running computation. This is one
pass through the records. A universal machine still needs a way to
use an unbounded collection of earlier writes in later operations.
