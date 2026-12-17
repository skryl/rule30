# One fixed clock phase for every authentic 0110 contact

[Lean result](../../../Rule30/CopperChimeResult.lean) · [Replay](copper_chime.py) · [Tests](../../../tests/python/copper/test_copper_chime.py)

Every marked cyclic tag program can be recoded so that **a genuine
command opening occurs at a positive multiple of 13 ordinary Rule 30
ticks exactly when its next four tape bits are a generated flag at the
designated contact**. The phase test takes no input, program, strobe
period, rank, or command number. The first zero of that flag is the
physical sender pin in a fitted trial.

**The qualification is essential.** The proof still needs the actual
command openings. Testing every thirteenth tick without a source of
authenticated openings would give spurious events. Separately, the fixed
station below covers one prepared trial per installation. Its preparation
computes the age through the trial. No single installation is proved to
deliver every late offer.

## Code and clock

The initial binary tape starts with `10`. Those two loader pops append
nothing. Each later group of twelve commands consumes one letter and
implements one macro step of [Siren](../../compass/siren/README.md).

| Letter | Code | Six bits left at offset 6 | Appendant |
| --- | --- | --- | --- |
| 0 | `010010101000` | `101000` | Empty |
| 1 | `100000100000` | `100000` | Original recoded word, or one flag at the marked instruction |
| Flag | `010111011000` | `011000` | Two flags |

At offset 0 a data one makes the ordinary write. At offsets 3 and 7
a live flag makes two separate copies. The tested zero at offset 6
lies between them. Every other command has an empty appendant.

For a binary word `w`, let `B([]) = 0` and `B(bw) = 1 + b + 2 B(w)`.
The Queue age at command `i` is `A(i,w) = 2^i (2 B(w) + 5)`. The
ordinary Rule 30 tick of an opening is the increase from the initial
age times the strobe length P. The only restriction on P in the phase
proof is that it is nonzero modulo 13. The mounted clock uses a power
of two.

1. Every whole codeword has body zero modulo 13. Adding a tail of
   whole letters leaves the residue of any suffix unchanged.
2. The loader makes the initial age zero modulo 13. After the first
   pop the remaining loader bit is zero and has body 1.
3. Of the 36 nonempty letter suffixes, only the flag suffix `011000`
   has body 4 modulo 13. This is exactly the condition for age zero
   modulo 13. Both empty and all other suffixes fail.
4. Positive time excludes initialization. A physical opening is then
   in phase zero precisely for this flag. This tests all binary
   offsets, including the loader, ordinary live writes and both
   reproducing writes.

`Chime.classify`, `segment`, `slotTest` and `timed` prove this calculation.
`Chime.execute`, `physical`, `cadence` and `events` put every authentic
opening on **the same ordinary orbit**. A mark occurs iff some true
opening is in phase zero. Obtaining the openings from the variable
duration moving parse still requires an external reader.

## A stationary trial

Fix a binary command i. `Chime.encoding p i` uses a finite input patch,
the Canal wall to its west and zeros to its east. The preparation
calculates its opening tick T and fits the clock at that actual raw
tap. The launch point is `q.origin` in the physical row, for
`q = Chime.socket p w i`. The detector watches sites 0 and 1 from
initialization.

There are `L = 13 (T + P)` return links. If the tap is high then the
station never sees `01`. A low sends the first `01` to the station at
`T + 72 + 129 L`, preserving the launch phase with an offset of 7.

* For trials at **any** command, accept iff the **first** `01` arrives
  in phase 7 modulo 13. An earlier wrong-phase `01` disarms this test
  forever. `Chime.exactFirst` proves the iff. A raw low outside a flag
  can send an ordinary wrong-phase pulse.
* For trials at commands `12j+8`, no phase guard is needed. The first
  `01` or the failure of the column-zero heartbeat suffices. Both are
  absent forever on a negative. See `localAlarm` and `watch`.
* A diagnostic flip of only the true low at the sending site prevents
  every downstream hit and rules out all old-head parses. See
  `diagnostic`. The ordinary execution uses no interventions.

## An uninterrupted tail of flags

[Quartz](../../../Rule30/CopperQuartzTail.lean) first runs [Drain](../../general/drain/README.md)
on the arbitrary marked target. Its terminal binary step n, when it
exists, presents a singleton one at the last instruction. Replacing that
last write with the Siren flag leaves a pure queue of one flag.
Thereafter each consumption **increases the number of flags by one**.
At macro step `n+1+k` the tape contains exactly `k+1` flags.
If no mark is reached, Drain stays live even when the original input
empties. These statements also give a monotone threshold for the
[Prism](../prism/README.md) indexed detector family.

Combining this with Chime gives two precise conclusions.

* On one moving execution, the entire phase-zero sequence of genuine
  positive-time openings is exactly `12j+8` for `j > n`. It is empty
  on a negative execution. Both executions make infinitely many moves.
  See `Chime.productive` and `tail`.
* Across separately fitted receivers for `12j+8`, every installation
  after n detects, and all earlier ones stay silent. There are no
  reports in any installation on a negative. See `threshold`,
  `permanent`, `noFalse` and `cofinite`. The quantifier over installations
  is still present.

A runtime source of authenticated openings could therefore drop
arbitrarily many offers, provided some later genuine phase-zero
contact is delivered. The remaining task is a physical way to select
and deliver such a contact without computing its date in advance.

## Reproduction

```sh
lake build Rule30.CopperChimeResult
python3 -m unittest discover -s tests -p test_copper_chime.py
c++ -std=c++17 -O3 native/copper_guard_bank.cpp -o /tmp/chime-bank
python3 -m research copper_chime --native /tmp/chime-bank
```

The source sweep checks 1,575 marked program and input cases, covering
163,737 visited command rows and 7,637 flag contacts through twelve
blocks. The example table `1`, empty, marked at the second slot,
with input `10`, reaches Drain's terminal singleton at step 111,179.
The subsequent phase-qualified binary commands begin at 1,334,168
and recur every twelve commands. A separate shortened native strip
and receiver-cone replay checks the three head polarities. It does
not run the enormous production dates. The infinite claims come
from Lean.
