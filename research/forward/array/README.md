# An expanding array of repeating NOR and OR gates

Each visit adds one new two-bit register. **All previous registers
execute again on their original rays.** Every register has its own
one-cell choice of NOR or OR. Its result overwrites the selector, then
appears on the second data ray. Both cells recover. The newest result
also supplies a new register and helps compute its selector.

A single Rule 30 orbit does this indefinitely. A finite input word can
choose the first gates. After that, each new selector comes from a
physical NAND of the preceding outputs. The two periodic backgrounds
and all observation times are independent of the input.

[Physical theorem](../../../Rule30/ForwardPhysical.lean) ·
[Write any finite word](../../../Rule30/ForwardWords.lean) ·
[Independent selectors](../../../Rule30/ForwardRevise.lean) ·
[Replay](forward_array.py)

## Inside one register

Ray `i` is the ordinary site `t−i` at tick `t`. Each register occupies
110 consecutive rays. The offsets below are relative to its first ray.
The pair `ab` lists the low-address bit first. Let `c` be the selector,
`d` the selected result and `e = d XOR b`.

| Sample | Ray offsets | Reading |
| --- | --- | --- |
| 0 | 12, 32 | Input pair `a, b` |
| 0 | 14 | Selector `c`, with 0 for NOR and 1 for OR |
| 1 | 14 | `d` |
| 2 | 32, 34 | `d, e` |
| 6 | 82, 102 | `d, e` |
| 6 | 84 | `NAND(d,e)` |
| Next visit, sample 0 | 12, 14, 32 | Original `a, c, b` |

Samples count inverse scans, **not elapsed ticks**. Just one ordinary
tick after sample 1, ray 14 holds `c` again. Replacing its sample-1 bit
by `v` in a diagnostic copy makes that next tick return the gate of
`a,b` selected by `v`. One and two ordinary ticks after sample 2,
ray 32 holds `NOT b` and then `b`.
[Selector return](../../../Rule30/ForwardRetake.lean) and
[data return](../../../Rule30/ForwardCommands.lean) prove these facts.
The matching copies of `d` need not be one another's only cause.

At the next visit the newest pair `d,e` is also found on the inputs
of a separate, newly allocated register. Unless the finite command
list specifies another value, its selector is the computed
`NAND(d,e)`. With no supplied commands the first three allocations
from input `10` are as follows.

| Register | Pair | Gate | High-ray write | New pair | New selector |
| ---: | --- | --- | ---: | --- | ---: |
| 0 | 10 | OR | 1 | 11 | 0 |
| 1 | 11 | NOR | 0 | 01 | 1 |
| 2 | 01 | OR | 1 | 10 | 1 |

At visit 2, all three rows execute together. At visit 3 the first
three execute again and a fourth row starts with `10`. Starting instead
with a single supplied 0 from input `10` makes the first gate NOR.
It produces `00`, which persists in every new register.

## What can be written and reread?

```sh
python3 -m research forward_array --start 10
python3 -m research forward_array --start 10 --commands 0
python3 -m research forward_array --start 10 --write 01101011 --more 4
```

The last command compiles selectors `00100011`. At every visit from
visit 7 onwards, sample 2 on the first eight high rays reads
`01101011`. The same word appears at sample 6 on the eight first
output rays. At the following visit it appears on the first input
rays of registers 1 through 8. [Gate.arbitrary](../../../Rule30/ForwardWords.lean)
proves this for every finite word. To request bit `v`, select OR if
`v` equals `a OR b` and NOR otherwise. The next pair is
`v, v XOR b`, so compiling the remainder needs just this pair.

There are three different kinds of sensitivity checks.

* **Two ordinary inputs.** Extend any script by one bit. Choosing 0
  versus 1 changes exactly ray 14 of the new register at its first
  sample, throughout the observed prefix including the entire following
  window. Earlier registers agree at every physical tick. Every subsequent
  newly allocated pair differs between the two runs. See
  [Gate.single and Gate.continued](../../../Rule30/ForwardCausal.lean).
* **One simultaneous diagnostic.** At sample 0 set any or all existing
  selector cells. The raw input pairs survive. Every old register now
  executes its chosen operation at every later visit. If the finite
  script has ended, only the newest selector affects the next new pair.
  [Gate.independent](../../../Rule30/ForwardRevise.lean) proves the repeated
  execution for a second ordinary initial row obtained by a finite
  change. [Gate.later_agreement](../../../Rule30/ForwardRevise.lean) compares
  that row with the diagnostic at all later ticks through the next
  window. [Gate.growing and Gate.diagnostic_next](../../../Rule30/ForwardResume.lean)
  cover the next allocation and the ordinary continuation.
  The changed initial row may differ earlier in time.
* **Clearing a computed bit.** In the automatic cycle, clear just the
  high-ray 1 at sample 2 of the newest `10` register. The next new
  pair changes from `11` to `00`. The [corresponding ordinary
  input](../../../Rule30/ForwardSignal.lean) leaves all older registers intact,
  reverses the phase of this high ray and generates only zero pairs
  thereafter. [ForwardBranch](../../../Rule30/ForwardBranch.lean) checks the
  changed carry and the entire unused tail. This test uses the
  two-register bank below with a final `10` pair and opcode `9C`.

The ordinary evolution requires no edits. The diagnostic copies test
which cells influence which outputs.

## Why neighboring data cannot spoil a gate

The register begins with the 40-bit [dual label](../../general/dual/README.md) for its pair
with offset 14 set to the command. The command already present in a
fresh label is NAND of the pair. For every incoming triple of scan
carries, [Gate.selected](../../../Rule30/ForwardSelect.lean) verifies that the
three scans through the modified label end as if the dual input were
`e,b`. The fixed opcode `9C` maps this to `e XOR b,e`, which equals
`d,e`. The second triple of scans emits the entire next label, including
its NAND, and restores the unused instruction stream. This works for
all four pairs and both selectors.

Write `H` for one physical tick in ray coordinates. Then

```text
H(x)[j] = x[j] XOR (x[j−1] OR x[j−2])
```

Negative rays are blank. Solving for `x` in increasing ray order gives
the [inverse scan](../../general/ring_scan/README.md) `T`. The first `w` rays return under
`H` and under `T` after `2^w` steps. Thus on that prefix `T^r` agrees
with the ordinary evolution `H^(2^w − r)` when the exponent is nonnegative.

## The sparse visits

For the selector array set `D=0`. A second layout permits `D` extra
registers before the first growing one. Define

```text
K[0] = 0
B[n] = 110D + 70K[n]
W[n] = B[n] + 110
K[n+1] = K[n] + 2^W[n]
```

The growing register allocated at visit `n` begins on ray `B[n]`.
For sample `r` of this visit, put `u=6K[n]+r` and `h=K[n+1]+2D`.
The date is zero if `u=0`, otherwise `2^(152+72h+24u) − u`. These
dates increase strictly through the seven samples and on to the next
visit. [ForwardBank](../../../Rule30/ForwardBank.lean) proves two properties.

1. The entire prefix through the next allocation, rays below `W[n+1]`,
   agrees with `T^u` of the initial tape.
2. At every later visit the first `W[n]` rays at each sample agree
   with those of visit `n`. The extra scan count is a multiple of
   `2^W[n]`. This return works for arbitrary tapes.

Between launches the dual packet executes `2^W[n]` transfers. The
first receives the chosen command. Every further default transfer
maps `a,b` to `a XOR b,a`, whose third power is the identity.
Since `W[n]` is even, the number of transfers is 1 modulo 3. The new
register therefore receives exactly the first transfer's answer.
The whole unused stock returns at each transfer.

[ForwardScript](../../../Rule30/ForwardScript.lean) installs command `n` in the
initial row by applying `T^(6K[n])`, setting the one selector and
applying `H^(6K[n])`. This is a finite construction of the seed.
The change is confined to rays `B[n]+14` through
`B[n]+14+12K[n]`. No later command can reach an earlier register.
A script of length `l` needs changes only below
`40+82K[max(0,l−1)]`. The left tail is the fixed ultimately periodic
stock for opcode `9C`. The right tail is blank. The bound on onset
plus period of the stock, before its 40-ray header, is `2^82`.
[Gate.encoding](../../../Rule30/ForwardPhysical.lean) pads the finite patch to
use the same repeating word and phase for every script.

## Independently programmable initial bank

The [bank theorem](../../../Rule30/ForwardArray.lean) allows `D+1` adjacent
110-ray records, each with any pair and any [two-output Boolean
function](../../general/dual/README.md). Each old pair repeatedly writes its XOR at offset
32 and its own chosen Boolean result at offsets 82 and 102. Only the
last initial record supplies the first new pair. All later pairs use
opcode `9C`. A [simultaneous diagnostic](../../../Rule30/ForwardRestore.lean)
can assign any vector of high cells at sample 2. On every later visit,
the input pair is then `a, v XOR a` and the sample-2 high cell is `v`
for each assigned value `v`.

## Reproduce the checks

```sh
lake build Rule30.ForwardArray
python3 -m unittest discover -s tests -p test_forward_array.py
g++ -std=c++17 -O3 -march=native tests/native/forward_array_replay.cpp -o /tmp/forward-array
python3 -m research dual --cases | /tmp/forward-array
```

[Python](forward_array.py) replays the local words in allocation order.
For the bank a [short representative](../../../Rule30/ForwardReplay.lean)
has the same 110 input bits as each fresh sparse window. For the
selector array the replay uses the emitted label, restored stock and
command at each launch. It omits the enormous gaps between windows.
Even the second growing register starts at ray `70 × 2^110` for `D=0`.

The [independent C++ replay](../../../tests/native/forward_array_replay.cpp) solves
the forward equation for 24 header cases, 729 incoming boundary
choices and 256 opcodes, giving 4,478,976 transfers. It checks 2,916
clear probes and runs ordinary ticks through a short prefix return
for all 24 headers. These are finite checks. The return, simultaneous
operation and unbounded allocation proofs are in Lean.

## Remaining gap

Only the newest pair and its selector control allocation. The other
records repeat their own computations. There is no general mechanism
for choosing an old address and using its stored result to update the
newest pair. After the finite script the newly generated pairs follow
a three-cycle or remain zero. A universal simulation and a stationary
halting detector remain open.
