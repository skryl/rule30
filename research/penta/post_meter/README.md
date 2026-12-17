# How much memory the stationary decoder needs

[Post](../post/README.md) translates moving observations into one fixed-site stream with unbounded computation. A stronger obstruction now covers **one prescribed query per incoming bit**. It applies to the general temporal transform on finite seeds with blank east, including just the first exposure at each depth of the [fixed path](../path/README.md). A detector tailored to a specific compiler and a sparse set of designated head queries remains open.

## A clock does not replace memory

[Meter](../../../Rule30/PentaPostRegister.lean) allows any bounded number of internal states. Equal states at a given time with equal new readings must lead to equal next states. The update and the output may use the absolute date for free. The initial state may even depend on the whole seed. The impossibility holds after any fixed warm-up.

For any positive `k`, no such meter observing site zero up through tick `d` can always give site `k` at tick `d+k`. This includes `k = 1`. The argument uses direct finite Rule 30 preparations.

1. Choose a time `D`. For each `j` between `2k` and `D`, put a single eastern high at site `j` at that time and keep the station dark from `D` through `2D`. [Echo.place](../../../Rule30/PentaPostEcho.lean) constructs this by solving the first `D` temporal XORs for the row at time `D`, prescribing zeros at subsequent station samples and clipping the prepared west to a finite prefix.
2. The left edge of that high moves west at speed one through the zeros. At site `k` its first arrival after `D` is at `D+j-k`. The corresponding query is `d = D+j-2k`.
3. Two different values of `j` require different internal states at `D`. A shared state would see identical samples and dates through the earlier query, where the required answers differ. The number of necessary states grows without bound.

[Post.clash](../../../Rule30/PentaPostRegister.lean) gives explicit witnesses for each state budget. The time-`D` image and the silence are two compatible conditions on the same initial row.

## Recovering the west, and the fixed path

Even predicting the polarity needed to recover the western bit at `-d` is impossible with bounded memory. Suppose a meter could do that. Run two copies, the second for a spatial translation by one. For the second copy at `d+1`, the western bit to recover is precisely the one recovered by the first at `d`. XOR with the second polarity to obtain the second raw reading. That is exactly site one at `d+1`, just ruled out. [Post.past_clock](../../../Rule30/PentaPostWest.lean) uses the pair of states to formalize this reasoning for every eventually periodic requested-time function.

The [first recorded exposure](../../../Rule30/PentaPostPath.lean) at depth `d` comes at `2^(d²)+1`. For `d ≥ 2`, the period bound on the first `d+1` right-moving rays reduces that query to time one. [Post.base_log](../../../Rule30/PentaPostPath.lean) therefore rules out a fixed finite meter supplying its XOR polarity. More generally, the meter can choose **any uniformly bounded offset** from `2^(d²)` using its state and the date, before reading the current bit. [Post.bounded_log](../../../Rule30/PentaPostResidue.lean) rules out even this choice. A bound `K` on the offset would need only a buffer of the previous `2K` reconstructed western bits to reduce it back to the impossible time-zero query. The [buffer lemma](../../../Rule30/PentaPostBuffer.lean) uses the finite light cone and left permutivity.

These statements concern the entire class of finite, blank-east rows. They do not rule out either unbounded offsets or a meter using additional structure of valid compiled inputs.

## What an external western tape can supply

For any fixed increasing schedule and any XOR mask depending only on earlier samples, the [sparse preparation](../../../Rule30/PentaPostSparse.lean) produces an arbitrary sequence of desired answers. Only site `-d` is reserved for a request at date `d`. Every unscheduled western site can be assigned independently in advance. Together these requirements determine the entire preparation uniquely. Every finite prefix can be realized with blank tails.

[Post.Sparse.optimal](../../../Rule30/PentaPostDiagonal.lean) gives a limitation even if all unscheduled sites are free. [Enumerate](../../../Rule30/PentaPostList.lean) every eventually periodic western preparation infinitely often. At request number `n`, prescribe the complement of the answer on the `n`th preparation. Every periodic preparation misses this one sequence arbitrarily late, whereas the unrestricted infinite preparation delivers it exactly. This is a worst-case result about programming arbitrary reports. It does not exclude a particular structured report stream from any individual periodic tape. Preparing the tape from desired reports supplies those answers externally.

## Small exact checks

```sh
python -m research penta_post_meter --depth 8
python -m unittest discover -s tests -p 'test_penta_post*.py'
```

The first command prints seven finite preparations. All have nine zero station readings from time eight. Their first highs at site one from time nine are delayed by zero to six ticks. The tests also check other offsets and all assignments of four requests on a nonuniform sparse schedule with fixed off-schedule bits.
