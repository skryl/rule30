# A stationary one-cell alarm for arithmetic programs

Watch **absolute site 1 at every tick**, starting at tick zero. Report
when its last eight values, in chronological order, are

```text
01000010
```

For any valid [Branch program](../branch/README.md), this word occurs
exactly when the final output is one. It then repeats every 17 ticks.
The reader needs only a fixed shift register. It never receives a start
time, an address, a count, the program or the input. The same orbit also
has an equivalent one-row spatial alarm on sites −14 through 1.

On a family of two padded unary fields, the accepted inputs are
**nonregular even as raw initial cell strings**. Both exteriors are
fixed. The proof counts the states a reader of the initial patch
would need, independently of how small the alarm is.

## The program

The initial selector is a bit. Each instruction supplies the next bit.

* A lookup `AB` returns A on zero, B on one.
* A comparison `c` initializes a signed count with the selector.
  Its list can include `inc`, `dec`, `tAB` (leave the count unchanged)
  and `sAB` (add the NOR of A and B). The comparison returns one
  precisely at final count zero. The final count in each comparison
  must be nonnegative. Intermediate counts can be negative.

All comparisons and lookups run under ordinary Rule 30. The program is
finite. Its duration $T$ and width $W$ are sums of per-instruction costs.

| Instruction | Ticks | Cells |
| --- | ---: | ---: |
| Lookup | 4,228 | 5,506 |
| Comparison with $r$ operations | $5156+3864r$ | $6766+5048r$ |

## Returning to the same site

Let $h=T+28$, $M=5h+34$ and $F=h+10M$. Place the initial selector
at the port beginning at site $6M+8-T+W$. At tick $T$ the output
port begins at site $6M+8$. Seven neighboring cells to its left
carry `1000001`. After eight ticks, the 13 sites immediately to the
right of $6M+8$ contain 4521 for output zero or 5629 for output one,
packed with the lowest site first. These are opposite outgoing memory
modes. In both cases the same two lower boundary bits drive the
receiver during these eight ticks.

The [turn](../../../Rule30/ReturnMemory.lean) takes another 20 ticks.
The bit then moves six sites left every ten ticks, preserving its
value at every hop. It reaches the latched receiver after $M$ hops.
Its preparatory material depends on duration alone.

| Event | Exact ticks for a positive output, $i=0,1,2,\ldots$ |
| --- | --- |
| Sites −14 through 1 read `1100110000101011` | $F+17i$ |
| Site 1 starts `01000010` | $F+1+17i$ |
| Site 1 completes that word | $F+8+17i$ |

A zero output produces none of these events at any tick. The landing time
enters the proof, and is absent from both detectors. The left initial
exterior has spatial period 816 with a fixed absolute phase for
$k\le -296-816(9h+60)$. The other exterior is blank from 42 sites
above the initial port onward.

### Excluding early words

Until the last 460 ticks before landing, site 1 follows a single
period-14 signal. This includes the entire earlier computation.
The next 450 ticks follow from the exact ten-tick columns of the
return wave. Among the last ten prelanding bits the proof uses
only the two ones at $F-7$ and $F-6$. Those follow from a fixed
nine-site neighborhood at $F-10$. At and after $F$, the column
repeats the 17-bit word given by 64645 on true or 64640 on false,
least significant bit first.

A finite kernel check rules out the eight-bit pattern across every
transition, even if the eight other prelanding bits are arbitrary.
The [trace proof](../../../Rule30/Quad/GliderLampTrace.lean) and
[signal proof](../../../Rule30/Quad/GliderLampSignal.lean) work for any
FastReturn handoff with $M\ge 3h+46$.

## What a reader of the initial patch must remember

Choose $0\le b\le a\le n$. Start at zero and use a single comparison
with two fields of $n$ slots each. The first contains $a$ increments
and the second $b$ decrements. Each ends in enough `t00` operations to
fill its slots. The count finishes at $a-b$ and the alarm detects
$a=b$.

Read the finite initial patch from high sites to low sites. For each
fixed $n$ its length is constant. The [layout proof](../../../Rule30/Quad/GliderLampLayout.lean)
splits the actual bits into $U_n(a)V_n(b)$ at the initial port minus
$3518+5048n$. The first factor is independent of $b$ and the second
is independent of $a$. This checks the compiled bits, including
the inverse-prepared region.

For any $i<j\le n$, append $V_n(i)$ after $U_n(i)$ and $U_n(j)$.
Both cases satisfy the promise and only the first alarms. A finite
automaton reading the initial bits must occupy different states
after every one of the $n+1$ first factors. This bound holds even
if it can be designed separately for each $n$.

This is a stationary physical detector with a nonregular input family.
The program still prescribes a finite computation time for each input.
There is no demonstration here of unlimited execution or continuous
access to growing writable memory.

## Replay

```sh
make preload_fast orbit_fast
python3 -m research quad_lamp c:inc,dec
python3 -m research quad_lamp c:inc,t00
python3 -m research quad_lamp 01 c:inc,dec 10
python3 -m unittest discover -s tests -p test_quad_lamp.py
lake build Rule30.Quad.GliderLampSignal
```

Both two-slot runs land at tick 658,852. The first shows temporal
word starts at 658,853, 658,870 and 658,887. The second shows none
through tick 658,894. The [replay](quad_lamp.py) prepares just the
initial light cone of the requested observations and evolves every
tick. The Lean proofs cover the entire infinite orbit.

## Lean results

The namespace is `Rule30.Quad.Glider.Lamp`.

| Module | Key results |
| --- | --- |
| [Plug](../../../Rule30/Quad/GliderLampPlug.lean) | `seam`, `emission`, `plug` |
| [Route](../../../Rule30/Quad/GliderLampRoute.lean) | `reaches`, `reports`, `detects` |
| [Tail](../../../Rule30/Quad/GliderLampTail.lean) | `tails`, `period` |
| [Block](../../../Rule30/Quad/GliderLampBlock.lean) | `Block.amount`, `Block.equal` |
| [Layout](../../../Rule30/Quad/GliderLampLayout.lean) | `Block.separation` |
| [Word](../../../Rule30/Quad/GliderLampWord.lean) | `Block.patch_bit`, `Block.independent`, `Block.states`, `Block.nonregular` |
| [Trace](../../../Rule30/Quad/GliderLampTrace.lean) | `early`, `pair`, `late` |
| [Signal](../../../Rule30/Quad/GliderLampSignal.lean) | `handoffSignal`, `signal`, `temporal`, `Block.heard`, `Block.signalStates` |
