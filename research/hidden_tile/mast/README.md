# A generated Queue read sets persistent memory

The physical detector tests one fixed word at **sites 5 through 23
on every tick**. The word is 0x546c4, with the lowest bit first.
Once the receiver stores a one, reports recur every fourteen ticks.
A stored zero gives permanent silence. Site 0 itself returns the
stored value at every multiple of fourteen after storage.

## A mark available only on a generated symbol

Use cyclic appendants (ε, 1, ε) with mark 2 and a two-bit tape ab.
The first instruction drops a. The second reads b and writes a
one exactly when b is one. The third instruction marks the head
of the resulting tape. Every possible mark therefore reads a
generated symbol.

| Tape | Writer tick | Third launch | Third tape | Stored by | Stored bit | First alarm |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| 00 | 6 | 54 | empty | 364 | 0 | never |
| 01 | 6 | 790 | 1 | 3724 | 1 | 3733 |
| 10 | 2 | 50 | empty | 700 | 0 | never |
| 11 | 2 | 786 | 1 | 3920 | 1 | 3929 |

[Mast.steps and Mast.report](../../../Rule30/HiddenTileMastQueue.lean)
in namespace Rule30.HiddenTile.Mast identify the raw moves and
every marked command on the actual orbit. The Queue clock has
period two, shape [0,1,0] and one raw program bit. The raw reader
serves only to identify the commands. Mast.detects proves agreement
between the source event and the ordinary physical detector for
all four inputs. Both positive locks occur strictly after their
generated launches.

### Single-cell tests

Each row below is a separate comparison. Flip exactly the specified
bit and continue with ordinary Rule 30. Every comparison stores a
permanent zero. The detector stays silent through the edit and
on every later tick. [Mast.causal](../../../Rule30/HiddenTileMastSites.lean) verifies the
address, polarity and loss of every positive Queue parse at that
launch as well as permanent absence of physical reports.

| Tape | Changed head | Tick | Site | Zero stored by |
| --- | --- | ---: | ---: | ---: |
| 01 | Writer | 6 | 72 | 322 |
| 01 | Generated | 790 | 849 | 4298 |
| 11 | Writer | 2 | 71 | 588 |
| 11 | Generated | 786 | 849 | 4256 |

The writer edits already store zero before the generated launch
would have occurred. The generated edits start from the unmodified
successful history all the way up to the launch.

## A second tuning for repeated marked opportunities

Switch to (ε, 1) with mark 0. This uses the same raw bit and the
two-entry shape [0,1]. The detector stores whether **any** marked
command occurs. On 11 it stores the first success before the second
launch at 786. Its subsequent reports are readouts of memory. The
[Duet receiver](../../compass_queue/flare_retry_duet/README.md) instead supplies
separate reports on each of the two marked opportunities.

| Tape | Marked launches | Stored by | Stored bit | First alarm |
| --- | --- | ---: | ---: | ---: |
| 00 | none | 364 | 0 | never |
| 01 | 790 | 3724 | 1 | 3733 |
| 10 | 0 | 448 | 1 | 457 |
| 11 | 0 and 786 | 630 | 1 | 639 |

On 01 the same writer and child comparisons still apply. On 10
and 11 changing only the initial marked head at site 77 gives
permanent silence, with zero stored by 364 and 1078 respectively.
That diagnostic change leaves the spacer in place and can leave the
family of valid encodings. See [Mast.first](../../../Rule30/HiddenTileMastVeto.lean).

## Installation

Start with u = 0x377f and v = 0. Place the low bit of u at site −1.
Replace the pair by

~~~text
(rotateRight14(u,1) XOR (u OR v), u)
~~~

and repeat one site farther west each time. The exterior from
site −2 westward repeats every 728 sites. The two tunings share it.

Install one 45-bit spacer at sites 0 through 44. The spacer uses
only the tuning and the original bit a. All spacers are identical
through site 23, covering every detector site.

| First bit | Generated-only tuning | Repeated-opportunity tuning |
| --- | --- | --- |
| 0 | 0xe3bc06029c7 | 0xe3bc06029c7 |
| 1 | 0x17daa96029c7 | 0xc7b406029c7 |

At site 45 install this same 37-bit Queue word in either tuning,
again low bit first, followed by zeros.

~~~text
d = 24 if a else 21
fuel = 0x1e5f68ec78 XOR (a << 32) XOR ((1−b) << d)
~~~

The input bits occur at their exact initial taps 77 and 45+d.
The first bit also selects a spacer and the second address.
Changing b at fixed a changes exactly its one tap, without
altering the spacer. The installer never runs the source.

## Protection and scope

[Mast.State.robust](../../../Rule30/HiddenTileMastLatch.lean) proves that even
arbitrary replacement of the suffix every tick from site 32 onward
cannot erase the hot setting. The cold setting tolerates the same
changes from site 13 onward. These are robustness comparisons.
All ordinary histories start with just the finite patch between
the common periodic exteriors and evolve autonomously.

The two [closed sets](../../../Rule30/HiddenTileMastTable.lean) contain
128 and 225 phase and window pairs. They check both possible
values at the next eastern site. The bounded
[entry certificate](../../../Rule30/HiddenTileMastTrace.lean) checks
the western condition and detector silence throughout each prelude.
All later ticks follow by induction. This establishes persistent
storage on two-bit tapes. It leaves arbitrary tapes and a reusable
reset mechanism open.

Import Rule30.HiddenTileMastSites. Run `python3 -m research hidden_tile_mast`
for an independent replay with a full light-cone margin and a
separate check of the two closed sets.
