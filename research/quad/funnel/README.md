# A 368-tick selector with a growing register

The output of a physical read chooses the next source. At each visit,
one bit selects site 17 or 18. Five ticks later the same site, 15,
holds the answer on either branch. The controller to its left has
reset. The processor brings the answer back to site 1 and repeats
indefinitely on the same Rule 30 orbit.

A small input family gives **two consecutive reads of the same
logical pair**. More generally, for any finite initial right word,
the register grows and every earlier word can be recovered from a
known suffix. The decoder for old words is external. The machine
itself accesses the newest record on every round.

## Follow the first two decisions

```sh
python3 -m research quad_funnel 001
python3 -m research quad_funnel 001 --record 1
python3 -m research quad_funnel 001 --source 1
python3 -m research quad_funnel --check
python3 -m research quad_funnel 001 --archive ......
python3 -m unittest discover -s tests -p test_quad_funnel.py
```

The three digits are P, A and B. For example, 001 reads A = 0 twice.
Changing only the first record to one makes the second read select
B = 1. The command with `--source` changes the first selected operand
instead. Both substitutions are separate diagnostic runs.

Set U to A if P is zero and B if P is one. Set V to A if U is zero
and B if U is one. These are physical readings on all eight ordinary
runs, including the cases in which the first result changes the address.

| Tick | Sites and values |
| ---: | --- |
| 0 | Sites 1, 11 and 14 hold P, A and B |
| 341 | Site 16 holds P. Site 17+P holds U XOR P. |
| 346 | Site 15 holds U. Sites 16, 355 and 362 hold P, A and B. Every site below 15 is independent of the input. |
| 368 | Site 1 holds U |
| 709 | Site 16 holds U. Site 17+U holds V XOR U. |
| 714 | Site 15 holds V |
| 736 | Site 1 holds V |
| 1,077 | Site 16 holds V and controls the next source |

The right word, starting at site 1 with its low bit first, is the
XOR of 199066, 217157·P, 1034·A and 270336·B. The three masks are
disjoint. Every site above 19 is initially zero. A single substitution
of the selected source at tick 341 or the record at tick 346 can
set the returned logical value to either bit D. The second access then
selects A or B according to D, across all choices of P, A and B.

## What continues for every input

Let p be site 1 at the start of any round. After 341 ticks site 16
holds p. When p is one, site 17 is guaranteed zero. The five-tick
gate computes the following function of the raw sites.

```text
if p = 0     answer = site 17
if p = 1     answer = NOR(site 17, site 18) = NOT site 18
```

The output is sensitive to a flip of site 18 exactly on the second
branch. On either branch setting only the chosen source to D XOR p
makes the answer D. A separate test can set only site 15 after the
gate. In either experiment, site 1 receives D and it controls the
next read. These local tests hold even when every future high bit
is arbitrary. The unmodified orbit needs no replacements.

Both branches restore the full left controller and the same timing.
The controller occupies sites through 0 at each home visit. Its
ultimately periodic left background is fixed across inputs. For
binary lists the encoder writes an additional final one to distinguish
trailing zeros. The stationary detector occupies sites −399 through 1.
It fires at tick t exactly when t is a multiple of 368 and the low
bit of the current word equals the requested bit. This is an exact
halting test for that predicate.

## The complete word and earlier writes

The program also has versions parameterized by two nonnegative
integers n and d. Each round lasts T = 206 + 162n + 10d ticks.
The controller advances by d sites and the register grows by
G = T − d positions. With controller end j, the selector starts at
j+1 and the write site is j+d+14n+1. The write happens 22n ticks
before the end of the round. The stationary example uses n = 1,
d = 0. Taking d = 1 places successive accesses at unbounded positions.

Let W(k) be the complete right word at visit k. Define the update
in a frame moving right one cell per tick by

```text
H(x) = x XOR ((x >> 1) OR (x >> 2))
W(k+r) >> (r G) = H^(r T)(W(k)).
```

Every bit of the old word lies on one of these rightward rays.
Each diagnostic edit occurs strictly to their left. Thus the same
formula holds after any sequence of ordinary visits and single-site
tests of the two kinds. At each reversal of H, the top bit stays
fixed. Knowing the two already recovered bits to its right determines
each next bit by XOR. The [Compass inverse](../../../Rule30/CompassArchive.lean)
therefore recovers W(k) at every age r, with no earlier words as
inputs to the decoder. For a nonzero initial word the rightmost one
of W(k) occurs exactly kG places above its starting index.

The `--archive` command checks the decoder against full rows. Each
dot denotes an ordinary visit. The diagnostic schedule `.ba1.0`
also tests chosen-source replacements `a` and `b` for logical zero
and one, and direct record replacements `0` and `1`.

This establishes a representation for the whole history, including
the outcomes of later branches. A physical operation that queries an
arbitrarily old word and brings its contents back to the controller is
still missing. The two-read formula above ends after the second
access. No universality theorem for this growing word update is known.

## Lean

Import `Rule30.Quad.FunnelMemory`. All names below are relative to
`Rule30.Quad.Funnel`.

| Files | Results |
| --- | --- |
| [Gate](../../../Rule30/Quad/FunnelGate.lean), [Port](../../../Rule30/Quad/FunnelPort.lean), [Loop](../../../Rule30/Quad/FunnelLoop.lean) | `execute`, `arrive`, `transfer` and `Ready.reset` establish both paths and a common arbitrary continuation. |
| [Route](../../../Rule30/Quad/FunnelRoute.lean), [Orbit](../../../Rule30/Quad/FunnelOrbit.lean) | `Armed.live`, `Cleared.edit`, `Ready.continues`, `stationary`, `expanding` and `tail` cover causal tests, every round and both backgrounds. |
| [Replay](../../../Rule30/Quad/FunnelReplay.lean), [Memory](../../../Rule30/Quad/FunnelMemory.lean) | `transferWord`, `replay`, `Memory.suffix`, `Memory.retained`, `Memory.archive`, `Memory.past`, `Memory.injective` and `Memory.unbounded` track every bit. |
| [Wire](../../../Rule30/Quad/FunnelWire.lean), [Watch](../../../Rule30/Quad/FunnelWatch.lean), [Machine](../../../Rule30/Quad/FunnelMachine.lean) | `timed`, `reports`, `encoded`, `pack_injective` and `correct` connect the fixed detector, initial row and simulation. |
| [Pair](../../../Rule30/Quad/FunnelPair.lean), [Report](../../../Rule30/Quad/FunnelReport.lean) | `Pair.initial`, `Pair.autonomous`, `Pair.both`, `Pair.firstThree`, `Pair.recordTest` and `Pair.sourceTest` certify the two accesses. |
