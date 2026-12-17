# A later Siren copy reaches a fixed clock

On one unedited Rule 30 history a marked one writes `0110`. Reading a
one from that new word produces **another literal `0110`**. The clock at
site 0 first fails its thirteen-tick return at tick **1,573,116**.
Change just the four data cells of that second write to any other word,
keeping the first write and every earlier row identical, and the clock
keeps its exact rhythm forever.

The first write alone cannot account for this alarm. The proof establishes
dependence on a later copy in a fixed context. It leaves open a receiver
for an independently timed mark, a bound on the number of missed copies,
and recovery after a fault. The marked head here is an input bit.
Universality remains open.

## Which machine runs?

The source has one marked phase with empty appendant. The two singleton
inputs `1` and `0` differ at site 495,089. Only `1` marks. The full
[Siren compiler](../../compass/siren/README.md) uses four phases with appendants
`0110`, `0110`, `0110`, empty, and pads the input with three zeros.
On these singletons one can omit those three inert pops and store a single
physical appendant `0110`. The resulting program writes the same flag
on every one. Lean proves equality of **every** subsequent positive
queue, including the partially consumed words, with the full Siren queue
three pops later. For `0` the compact queue empties after one pop.

| Tick | Pop count | Compact queue | Physical role |
| ---: | ---: | --- | --- |
| 0 | 0 | 1 | Marked singleton |
| 170 | 1 | 0110 | First four generated taps |
| 182 | 2 | 110 | Read the new head one |
| 2,878 | 3 | 100110 | The final four taps form the next flag |
| 45,902 | 4 | 001100110 | A second child from the other one |
| 45,998 | 5 | 01100110 | Two complete flags |

The first four tap offsets are 30, 29, 27, 24. They carry `0001` at
initialization. The four copy offsets are 23, 16, 15, 12. They carry
`1001` when the generated head is read at tick 182. Add 495,057 and the
tick to each offset. At tick 2,878 the actual copy cells in tape order
are 497,958, 497,951, 497,950, 497,947.

The same loaded Binary clock executes all future commands. At pop count
`1 + 4k` the queue has `k + 1` flags. The physical four-bit checks above
are specific to the first write and the first child. The general queue
decoder uses calibrated moving data taps.

## What reaches the detector?

The positive row and control share a period-533 western wall, a fixed
western preparation and a zero eastern tail. The patch at sites 1 through
495,097 ends in a 41-bit field, low bit first. Use `0x1af871ea6a1` for
the marked run or `0x1ae871ea6a1` for the control. The raw program at
495,095 through 495,098 includes the first zero of the eastern tail.
The runner constructs the western preparation once with the marked
reference. It never consults a launch time to change the evolution.

At tick 12,076 the proof checks a row against a Canal wall near site
496,141. On the positive history a regenerative packet starts one
station west at site 496,100 after 139 further ticks. The 12,100 hops
to the origin each cost 129 ticks. Adding `n` western stations and
shifting the entire patch by `41n` adds `129n` ticks to the first
`01` at sites 0 and 1.

At the base placement, 121,007 successive port samples leave the
oscillator intact. The sample at tick 1,573,108 admits the packet,
sites 0 and 1 first read `01` at 1,573,115, and sites −3 through 0
read `0010` instead of `0011` one tick later. A fixed comparison of
site 0 with itself thirteen ticks earlier suffices. The detector never
uses the Binary parser or a list of launch times.

The control and every wrong assignment at the second write reach
forward-invariant quiet prefixes. Flipping any one of the four first-write
bits at tick 170 or any one of the three surviving bits at tick 182 also
prevents the clock break forever. These edits are separate causal
diagnostics. No claim is made that they leave a valid tag computation.
The first write may prepare the successful route, so these experiments
do not establish that an earlier transmission independently failed.

## Verification

```sh
make preload_fast orbit_fast
python -m research watch_head_canal_refrain all --preview
python -m research watch_head_canal_refrain 1 --scan
python -m research watch_head_canal_refrain 1 --edit 0000 --scan
python -m research watch_head_canal_refrain 0 --scan
python -m unittest discover -s tests -p test_watch_head_canal_refrain.py
lake build Rule30.WatchHeadCanalRefrainResult
```

The [runner](watch_head_canal_refrain.py) checks the launch neighborhood
with scalar or accelerated light cones. Full AVX-512 scans of the three
displayed cases checked the fixed pair on every tick through 1,573,115.
The [Lean result](../../../Rule30/WatchHeadCanalRefrainResult.lean) proves the
unbounded silence claims. See [source correspondence](../../../Rule30/WatchHeadCanalRefrainSource.lean),
[physical contacts](../../../Rule30/WatchHeadCanalRefrainContacts.lean), and
[continuous oscillator histories](../../../Rule30/WatchHeadCanalRefrainHistory.lean).
