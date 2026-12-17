# A written bit chooses the next destination

**Every 512 ticks**, Rule 30 complements one of two independent records
Y and Z. On the **next** sweep, the newly written value chooses which of
two further records U and V to complement. Both pairs keep their
unselected bits. The rule repeats on a single orbit.

The same circuit also supplies two fresh operands to a gate. Its answer
determines how soon a scan reads a rewritten bit. The entry record is
always at the same physical address. The scan itself works at
arbitrarily large depths.

## Follow a write

A ray j occupies site t+j at tick t. The lowest seven controlled rays are

| Ray | 4 | 3 | 2 | 1 | 0 | −1 | −2 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Bit | A | Y | Z | U | V | R | T |

All seven initial bits are free. Put bits 1 through 46 of
`0x785ffbe7da20` at rays 5 through 50 in increasing order and zeros
above. Data below −2 are unrestricted. A blank exterior on both sides
works. The [replay](watch_head_pipe.py) takes two input bits YZ.

```sh
make orbit_fast
python3 -m research watch_head_pipe 01 --slot 2
python3 -m research watch_head_pipe 00 --slot 2
python3 -m unittest discover -s tests -p test_watch_head_pipe.py
```

Here are the simultaneous updates to the five high bits.

| A | New A | New Y | New Z | Select bit B |
| --- | --- | --- | --- | --- |
| 0 | 1 | NOT Y | Z | Z |
| 1 | 0 | Y | NOT Z | Y |

| B | New U | New V |
| --- | --- | --- |
| 0 | U | NOT V |
| 1 | NOT U | V |

A alternates. B is the bit **retained on this sweep** in the first
pair, hence precisely the bit **written on the preceding sweep**.
For instance, when A is initially 0 the first sweep changes Y. At the
next handover Y selects the second write. Changing Y alone at that
moment exchanges the destinations. Changing Z alone leaves them as
they were. This is true for all four possible states of U and V.

## Two new operands reach a gate

Initialize A and U to 0 and V to 1. Leave Y, Z, R and T arbitrary.

| Tick | Observation |
| --- | --- |
| 512 | Y₁ = NOT Y, Z₁ = Z, U₁ = V₁ = Z. The old R is intact. |
| 1024 | U₂ = U₁ XOR Y₁ and V₂ = V₁ XOR (NOT Y₁). |
| 2048 | R′ = R XOR ((NOT Y₁) OR U₁). T′ = T XOR (NOT R′). |
| 4096 | R returns and T holds T XOR (Y OR Z). |

A, Y, Z, U and V and the entire program return every 2048 ticks.
Therefore the table holds on every group of sweeps. R can alternate,
and the next write on T responds to its new value.

Three separate diagnostic comparisons clarify the dependencies.

* Either bit can be supplied at each of Y and Z after one sweep.
  Only the one just written selects the next U or V update.
* Supply arbitrary values at Y₁ and U₁ alone. The same expression
  for R′ still holds. More generally, at **any** sweep boundary with
  A = 1, running 1536 ticks XORs the implication `Y → U` into R,
  independently of both Z and V.
* Supply either value at R′ alone. Another 2048 ticks update T with
  the corresponding new R.

The unedited execution uses ordinary Rule 30 throughout. The
diagnostics test individual links. They do not assert that an edited
row will recover the original program state at a later handover.

## The returning scan

Start R at zero. At tick 2048 R holds the OR of the original Y and Z.
From ray 0 a [nearest-one scan](../contact/README.md) then either
stops at R or reaches T. The first subsequent launch visiting T is at
2048 ticks for inputs 00 and 4096 ticks otherwise. The scan reads T
and complements it at contact. Its next visit reads exactly what it
wrote. T can start with either value. Values between visits can change.

This extends to every level i. Launches are the multiples of 2048
ticks. Start from the same five input cells and a blank region below
ray 0. Define slot i as the first negative ray carrying 1 after
`2048 × 2^i` ticks for 00, and after `4096 × 2^i` ticks otherwise.
The slots are strictly farther left as i increases, starting at −2.
Now the initial bit at any chosen slot and **all** lower data may be
arbitrary. Every positive multiple of the indicated time reaches it,
with no intervening visit among the launches. A single completely
blank lower region works for all levels simultaneously.

A finite encoding can also give the entire lower region the meaning
of an unbounded count. Start from the blank lower region and advance
n+1 visits to T, translating back into ray coordinates. This encodes n.
At a common 4096-tick clock, 00 advances the count by two and the
other choices advance it by one. The proof covers the entire row and
all digits beyond the carry.

## Proof and checks

Import [WatchHeadPipeCounter](../../../Rule30/WatchHeadPipeCounter.lean).
The namespace is `Rule30.HeadPipe`.

| Module | Results |
| --- | --- |
| [Pipe](../../../Rule30/WatchHeadPipe.lean) | `transition` checks all 128 combinations in parallel in the Lean kernel. `third`, `fourth` and `clock` give the shorter logical descriptions. |
| [Rows](../../../Rule30/WatchHeadPipeRows.lean) | `Ready.forever`, `move` and `consume` place the table on unbounded physical rows. |
| [Gate](../../../Rule30/WatchHeadPipeGate.lean) | `Ready.replace`, `Ready.gate`, `Machine.run`, `operands`, `step`, `dependency` and `forever` prove the gate and tests. |
| [Visit](../../../Rule30/WatchHeadPipeVisit.lean) | `Machine.branch`, `visit` and `entry` establish the common first address. |
| [Bank](../../../Rule30/WatchHeadPipeBank.lean) | `Armed.program`, `Armed.always` and `bank` link these operations to reads, writes and exact next visits. |
| [Counter](../../../Rule30/WatchHeadPipeCounter.lean) | `locations`, `blank`, `decode`, `controlled` and `ripple` verify the growing register. |

The search extended temporal columns one ray at a time. Given the two
columns on the right, integrate their OR by cumulative XOR from each
possible starting bit. This reveals which bits return to their original
value after a sweep. The [tests](../../../tests/python/watch_head/test_watch_head_pipe.py) compare
this construction with the register table and with forward Rule 30.
The AVX-512 replay checked eight sweeps on each of 128 inputs. Separate
slot-four runs reached tick 131,072 on the longer branch.

## Limits

The five high bits return every four sweeps. Their changing selections
are useful inside a cycle. The OR signal driving the unbounded register
regenerates from the same inputs each cycle. The deeper slot locations
and decoder can depend on those inputs. There is no instruction here
that brings an arbitrarily deep result back into the five high bits.
A controller that moves on to new data or another feedback mechanism
would be needed for that.
