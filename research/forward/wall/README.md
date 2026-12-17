# A growing bank that writes the old records again

Start with **one 1 on a blank line**. On a specified sequence of
sweeps, every sweep adds a two-record controller. Every older
controller changes one record, keeps the other and uses the newly
written value on the next sweep. Its two targets alternate. After
two sweeps both targets have changed. After four both are back.

A separate controller on this same orbit runs every eight ticks
without interruption. Alternatively, load any finite number of
controllers with independent control and data bits. All of these
keep working on the growing schedule while new controllers appear.

[Main physical theorem](../../../Rule30/ForwardWall.lean) ·
[Uninterrupted controller](../../../Rule30/ForwardWallRoot.lean) ·
[Two-stage writes](../../../Rule30/ForwardWallRelay.lean) ·
[Replay](forward_wall.py)

## What the first controller does

The following observations start at tick 6 on the one-cell seed.
Rays 7 and 8 hold targets Y and Z, and rays 9 and 10 hold U and V.
Ray j means the ordinary physical site t−j at tick t.

| Tick | Hand | YZ before | YZ eight ticks later | Read on U twelve ticks later |
| ---: | ---: | --- | --- | ---: |
| 6 | 0 | 01 | 11 | 1 |
| 14 | 1 | 11 | 10 | 0 |
| 22 | 0 | 10 | 00 | 1 |
| 30 | 1 | 00 | 01 | 0 |

On each row the selected bit has changed eight ticks later.
In a separate comparison, flip just that changed site at that time.
The indicated U read reverses. The comparison is a dependency test.
All rows of the table use ordinary Rule 30 alone.

## A second pair of writes

Each controller holds a mode bit M and a hand bit A. The selected
address is S = M XOR A. Address 0 selects Y and 1 selects Z.
Two ticks after the start the hand cell holds NOT S. After eight
ticks the hand has changed, so the next operation selects the
other record. The mode is preserved.

Start when A = 0. The table gives changes to a second pair, U and V,
from the start to the end of **two** operations. A subscript 1
denotes the value just after the first write.

| Mode | First operation | U changes by XOR with | V changes by XOR with |
| --- | --- | --- | --- |
| 0 | Toggle Y | Y₁ | NOT Y₁ |
| 1 | Toggle Z | 0 | Y equals Z₁ |

In mode zero exactly one of U and V changes, selected by the just
written Y. For every input the changed Y switches again at the
next two-operation visit. Mode one compares the changed record
with the untouched record. The equality test repeats with the
complemented inputs. These are persistent values at the indicated
boundaries. [Active.relay and Active.relay_edit](../../../Rule30/ForwardWallRelay.lean)
also separate the effects of a single intervention. In mode zero
flipping Y₁ reverses the later U result. It also reverses V exactly
when U₁ is zero. In mode one flipping Z₁ reverses V exactly when Y
is one.

## Reading every write

The transition below works in either mode on all four arbitrary
data bits. At the next visit let Y, Z, U, V and A denote the five
current bits, including the previous write. Read the indicated
scratch cell four ticks into this visit.

| Mode | Current hand | Previously written | Scratch and its new value |
| --- | --- | --- | --- |
| 0 | 0 | Z | U XOR Y XOR Z |
| 0 | 1 | Y | U XOR NOT (Y XOR Z) |
| 1 | 0 | Y | U XOR NOT Y |
| 1 | 1 | Z | V XOR NOT Z |

Every row is sensitive to the freshly written value, for either
value of the other record. The two mode-zero reads include the
other record as a mask. In all four cases a change of just the
written physical site survives the entire gap between visits and
reverses the indicated scratch result.

[ForwardWallEdit](../../../Rule30/ForwardWallEdit.lean) proves three separate
comparisons. Changing the starting hand exchanges the targets on
every later sweep. Changing the computed bit at tick two reverses the
write on Z in mode zero or Y in mode one. Changing the written record
reverses its next read. All earlier rays are protected. The
[transfer proof](../../../Rule30/ForwardWallTransfer.lean) allows arbitrary
substitutions after the driving pair and follows every subsequent
visit to this controller.

## Finding a new controller

In ray order the forward rule is

```text
H(x)[j] = x[j] XOR (x[j−1] OR x[j−2])
```

Missing bits are zero. On a finite nonempty row let R be the largest
ray carrying a 1. The last 1 advances by two rays per tick. At
P = 2^(R+200) every ray below R+200 has returned. Thus there is a
long zero interval, then at least one new 1 farther out.

Find the first such 1 at D. Starting at ray D+1, find the first
equal adjacent pair, at j and j+1. A pair always exists because
the row still ends in zeros. The zero gap keeps the 1 at D fixed
for 80 ticks. The following two bits therefore complement every
tick. Each alternating pair farther out drives the next cell in
the same way. Both cells of the first equal pair complement every
tick and remain equal.

From j+1 through j+9, one of the next eight phases has this form.

```text
0  (NOT M)  0  M  A  Y  Z  U  V
```

At this phase the controller is ready. Its delay d is in 0 through
7. The [local proof](../../../Rule30/ForwardWallCore.lean) checks the full
transition on all 64 control and data choices. The first five cells
set the phase independently of Y, Z, U and V. The
[gap proof](../../../Rule30/ForwardWallIsolated.lean) and
[placement](../../../Rule30/ForwardWallWindow.lean) apply to any nonempty
finite seed. At the very first 1 of the single-cell seed the
driving pair is permanent. The first ready phase is tick 6.

## One growing schedule

Starting with maximum ray R₀ and T₀ = 0, use

```text
Pₙ      = 2^(Rₙ+200)
Tₙ₊₁    = Tₙ + Pₙ
Rₙ₊₁    = Rₙ + 2Pₙ
sweep n = Tₙ + 8(n mod 8)
```

The controller found at Tₙ₊₁ enters the bank at sweep n+1.
Keep its base j and delay d forever. Its visit on any subsequent
sweep starts d ticks after the sweep begins. Thus all active
controllers can be read across **eight consecutive rows**, regardless
of the size of the bank. The measurements leave the orbit untouched.
Addresses come from bounded searches on finite rows. The sweep dates
depend only on the initial width.

In eight ordinary ticks after a visit, the pair has been written.
Its complete nine-cell word at the next visit agrees with that
output. Usually the intervening gap is the whole prefix period Pₙ.
Every eighth time the gap is 64 ticks shorter. On a driven pair
all 512 nine-bit words return in 64 ticks. The missing interval
is supplied by this identity even if the data have been changed.
Raw bits may vary between the stated times.

[ForwardWallGrowth](../../../Rule30/ForwardWallGrowth.lean) proves the
simultaneous growing schedule. The distance between successive
bases exceeds 198 rays. [ForwardWallInput](../../../Rule30/ForwardWallInput.lean)
installs independent records at bases 181+200i, each with delay
zero. The end bit at ray 200N gives the one-cell seed when N is zero.

## Replay and limits

```sh
lake build Rule30.ForwardWall
make orbit_fast
python3 -m research forward_wall --sweeps 8 --native
python3 -m research forward_wall 001011 110011 --sweeps 4 --native
python3 -m research forward_wall --remote 16 --native
python3 -m unittest discover -s tests -p test_forward_wall.py
g++ -O3 -std=c++17 tests/native/forward_wall_replay.cpp -o /tmp/wall
/tmp/wall --direct
```

The programmed-bank replay uses the proved phase reduction on the
initial bank. The native C++ replay takes direct forward steps on
the first 128 rays of the one-cell orbit through tick 2^28. At
tick 2^16 it finds a 1 at ray 41 after the gap. The first equal pair
starts at ray 43, and the controller is ready five ticks later.
It toggles Y. The indicated read on U is zero and the comparison
reads one. These short examples demonstrate the local mechanism.
The very large growing-clock dates are covered by the Lean proof.

**Remaining gap.** Each record's mode stays fixed and its hand
alternates. The first pair selects writes to the second within the
same controller. The proof gives no transfer of a chosen record's
result into a different controller's instruction. The growing bank
does not yet implement general memory access or establish universality.
