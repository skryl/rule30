# Pivot · neither the raw high nor the comparison results suffice

[Octet](../octet/README.md) admits many genuine high decoys.
Its later comparisons alone classify that promise. Pivot enlarges
the source family. **On every length with n ≥ 1 both the raw Queue
bit and a later physical comparison are needed, even on unedited
legal inputs.** At least ⌈n/8⌉ distinct later trial positions work
as the unique veto on different high decoys. They share the same
period, phase, ray, tap date, trial dates and fixed detector.

| Offered raw tape | Queue bit at contact | All comparisons agree | Site 2 |
|---|---|---|---|
| Intact | High, first generated mark | Yes | First missed high at 209T+314 |
| Selected open tape | Low, no nonempty parse | Yes | Exact period 11 forever |
| Exposed deletion | High, no nonempty parse | No, one disagreement | Exact period 11 forever |
| Other negatives | Varies | No | Exact period 11 forever |

The monitor is the single ordinary site 2. The missed high in
`01111011111` is followed one tick later by the first spatial
`0011` on −2..1. The unmarked sources keep writing indefinitely.
The raw and stationary reports are proved equivalent for this
promise at every length.

## Source and length-only selection

Use the same [SparseTag](../../../Rule30/SparseTag.lean) frames as Octet.
The intact tape U^(n+1) D U^n E first marks at command 42n+59,
after a whole pass of 28n+42 commands. The original 2n negatives
delete one of the first n U writers, with or without a harmless
high at frame offset 6. Add n+1 open tapes indexed 0 through n.
Every open tape replaces the final E frame by zeros. For i < n
it also replaces U at i by zeros. The enlarged promise is fixed
before choosing any clock alignment.

Removing E decreases the launch rank by G = 2^(84n+115).
The observed moving column complements after
H = 2^(126n+178) = G · 2^(42n+63) reference epochs. Start at
the common dense phase found by Octet, plus a full period 2H.
Inspect the n+1 open contacts on the reference column.

* If one is low, fix its first index p and stop.
* If all are high, subtract G from the phase. The former open
  readings are now the intact reading and every single unadorned
  U deletion reading. This new phase keeps the intact high and
  retains a high variant for each old exposed index.

After H/G such steps the intact reading would be low. Hence the
search must stop sooner. The phase and p are fixed for the whole
length. Trial i+1 compares offset 7 of left U frame i against
offset 7 of right U frame i. If i=p the right operand comes from
the final E bit instead. When p=n no rewiring is needed.
On open tape j the pairs read (i≠j, i≠p). All comparisons agree
exactly when j=p. This equality of **results** allows a physical
00 pair where the intact trial has 11.

## Physical tests and scope

As in [Duplex](../duplex/README.md), the t=0 finite strip
uses inverse steering. The offered tape supplies its ordinary raw
launch rank and literal control bits. The large reference scan,
including one full period for Octet and at most H/G further steps
over n+1 fixed offsets, depends on length only. It can be
prohibitively expensive. The Queue period is 2^28. For contact
date t and trial count C as in Octet, K=t+C, T=9K+1 and initial
ray q=159+104T+7K+1. Every board agrees below 142+72T+32u
through tick u≤T. At tick t+9k the register is at m=q+t−7k.
Its operands are at m−7 and m−6. The former site is the new
register nine ticks later.

Changing only the actual contact bit vetoes the intact run forever
and makes the selected open tape report. That tape is the only
one that reports after such a change. A single intervened operand
on the intact run also vetoes it forever. On a high decoy either
operand at its sole disagreement suffices to restore both events.
At every earlier trial all 19 local sites agree with the intact
run. At the rejection trial the entire western half through the
register differs in one cell. All diagnostic edits are separate
runs. The ordinary evolution receives no further input.

This remains a prepared date for one generated mark and later
literal comparisons. The source promise has a regular separator.
There is no general untimed search for the first marked command
here. In particular the later trials are not repeated parses of
a freely advancing Queue.

## Verification

Import `Rule30.WatchHeadCanalPivotResult`. In
`Rule30.SparseTag.Octet.Pivot` the main theorems are `works`,
`advancing`, `continuing`, `bothNeeded`, `primary`, `arbitrary`,
`positiveEdits`, `onlyRestore`, `prior`, `single` and `common`.

    python -m research watch_head_canal_pivot
    python -m unittest test_watch_head_canal_pivot.py

The executable runs the real source and checks the exact launch
gap. It separately exercises the alignment argument on small
complementary columns and all four possible wirings at n=3 on
a short physical sender. In that reduced replay the selected
open input stays at register history 00000, while the single
contact edit gives 11111 and first loss/alarm at 9928/9929.
Lean proves the actual full-scale coupling and infinite silence.
