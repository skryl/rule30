# Rule 30 Programmable Computer

**[Simulator](https://rule30.computer/)** ·
**[Instructions](https://rule30.computer/#instructions)** ·
**[Circuits](https://rule30.computer/#circuits)** ·
**[Universality](https://rule30.computer/#proof)**

One row of black and white cells spells **RULE 30** in 56 instructions.
The initial row holds the program and two input bits. Every tick, every
cell applies `left XOR (center OR right)`. The simulator reads one output
bit per instruction. All 316 ticks run without outside input.

[![Rule 30 spells seven characters one bit at a time. Watch the recording.](docs/rule30-demo.gif)](https://rule30.computer/rule30-demo.mp4)

**Is Rule 30 Turing universal?** Still open. An observer can follow
any cyclic tag program on a single run. A [halt routine](COMPASS_SIREN.md)
writes a permanent stop symbol on the simulated tape. A separate
[growing word machine](QUICK_LIBRARY_STEER_SIGNAL.md) signals a stop
at one fixed cell. The [open problem](guide/universality.md) is to
get an unmistakable signal for arbitrary programs.

**A fixed alarm beyond finite-state recognition.**
[Run the 14-phase program](https://rule30.computer/#circuits?demo=growth&mode=sparse&t=29784).
It writes a new bit, reads it at phase 3 and triggers a 13-cell
detector. The [proof](SPARSE_TAG.md) covers every finite binary tape.
No finite automaton reading the original input once can predict all
the outcomes. The installer builds a comparison specific to this
decidable program. The detector needs no clock or moving reader.
[A second installation](SPARSE_TAG_FRAMES.md) meets the full Lean
construction checklist for this table. It also supports a separate
reader that recovers the input and elapsed depth from cells, then
reconstructs the source frame externally.

**Can the tape grow forever without a false report?** [Ribbon](COMPASS_BELL_CREST_RIBBON.md)
covers the cyclic appendants `1, 1, 01`, with a one in the middle slot
marked. Five adjacent cells report on the first marked command. A
second fixed alarm reports 29 ticks later. Both stay silent if the
tape empties without a mark or keeps running unmarked. The installer
uses two finite-state passes specific to this program. A
[growing version](https://rule30.computer/#circuits?demo=growth&mode=bgrow&word=2%2F101101101&t=4330)
can keep appending forever while both detectors stay silent.

**One receiver, two outcomes.** In a [two-command Queue](WATCH_HEAD_CYCLE.md),
[input `1`](https://rule30.computer/#circuits?demo=growth&mode=qcycle&t=2140) generates the first marked one at tick 305. A fixed pair
reports at 2,140. [Input `10`](https://rule30.computer/#circuits?demo=growth&mode=qcycle&word=10&t=3330) keeps rewriting forever and never reports.
The proof covers all seven tapes through length two. A separate
[guard](WATCH_HEAD_SIEVE_DRIVEN.md) rejects four early contacts.
[Flare](COMPASS_QUEUE_FLARE_PREFIX.md) handles any number of initial
zeros with a delay prepared from the input length.

**Try the physical tests** · [Which write?](https://rule30.computer/#circuits?demo=growth&mode=qfirst&t=14180) · [Four false starts](https://rule30.computer/#circuits?demo=growth&mode=qsieve&t=3036) · [Flip a Bell signal](https://rule30.computer/#circuits?demo=growth&mode=bstation&t=396) · [A second pass](https://rule30.computer/#circuits?demo=growth&mode=aperture&t=235)

Two more stationary alarms cover inputs of unbounded length.
[Aperture](COMPASS_BELL_APERTURE.md) reports at a time determined by
the first generated mark. [Loom](FORWARD_LOOM_LATCH.md) stays silent
even on a family whose tape doubles forever. Each handles a particular
decidable program. For arbitrary programs [Crest](COMPASS_BELL_CREST.md)
still needs an external reader with unbounded memory.

**How much can one cell tell us?** [Shutter](FORWARD_LOOM_SHUTTER.md)
checks whether the first of two unbounded counts is smaller by watching for
77 zeros followed by `110`. A finite automaton reading the initial
patch once cannot do this for every size. The test still has a
decidable rule. [Sieve](WATCH_HEAD_SIEVE_BLOCKS.md) now handles
arbitrarily many earlier writes on a prepared family. In
[Twin](WATCH_HEAD_TWIN.md), two input bits can be arbitrarily far
apart. A fixed nine-cell alarm reports if either makes a fresh one.

**Can the mark time vary at the same length?** [Crest Relay](COMPASS_BELL_CREST_RELAY.md)
has n+1 independent input sites, n+1 possible first-mark times and
one endless silent run. The same four cells listen throughout.
[Move the first mark](https://rule30.computer/#circuits?demo=growth&mode=brelay&t=2024) by changing one bit.
This version covers a restricted grammar for a single three-rule table.

**What happens after a miss?** [Batch](COMPASS_BELL_BATCH.md)
checks any list of paired bit strings. Each successful equality test
resets the receiver. The first unequal digit causes a report one
tick after its comparison. The encoder prepares all operand digits
in advance.

| Try an experiment | Watch for |
| --- | --- |
| [Queue relays](https://rule30.computer/#circuits?demo=growth&mode=qcanal&t=1529) | A new bit controls a packet. Each relay adds 129 ticks. |
| [Two-input guard](https://rule30.computer/#circuits?demo=growth&mode=qnor&t=1800) | Two low inputs release a signal after earlier writes. |
| [False alarm](https://rule30.computer/#circuits?demo=growth&mode=qrearm&word=0&t=1296) | A periodic receiver fires even though the source tape emptied. |
| [Bell growth](https://rule30.computer/#circuits?demo=growth&mode=bgrow&t=4301) | A generated head at command 28 triggers a second alarm 29 ticks later. |
| [14-phase loop](https://rule30.computer/#circuits?demo=growth&mode=sparse&word=01000000001000&t=156129) | The source keeps rewriting and the detector stays silent forever. |
| [Queue Twin](https://rule30.computer/#circuits?demo=growth&mode=qtwin&t=1560) | Either of two surviving letters can cause a fresh write. |
| [Queue Switch](https://rule30.computer/#circuits?demo=growth&mode=qswitch&t=12) | One changed tap reverses the verdict on a separate copy. |
| [Crest Relay](https://rule30.computer/#circuits?demo=growth&mode=brelay&t=2024) | Site 12 shows the inverted head 18 ticks before the fixed report. |
| [Compare records](https://rule30.computer/#circuits?demo=growth&mode=batch&t=14896) | Two matching ones reset the register before a later mismatch. |
| [Race two counters](https://rule30.computer/#circuits?demo=growth&mode=shutter&t=886) | Site zero goes high on both branches. The third reading distinguishes them. |

## Reading guide

The [whitepaper](https://rule30.computer/rule30-computer.pdf) opens with
the [proof standard](https://rule30.computer/rule30-computer.pdf#page=2)
and a [chapter index](https://rule30.computer/rule30-computer.pdf#page=3).
The guides below follow the same order.

| Guide | What to explore | PDF |
| --- | --- | ---: |
| [I. Programs and finite control](guide/programs.md) | Print seven characters, evaluate formulas and run a four-state automaton. | [5](https://rule30.computer/rule30-computer.pdf#page=5) |
| [II. Signals and feedback](guide/signals.md) | Follow a bit across the row and back to the gate that wrote it. | [16](https://rule30.computer/rule30-computer.pdf#page=16) |
| [III. Memory and writes](guide/memory.md) | See a stored answer choose the next address. | [29](https://rule30.computer/rule30-computer.pdf#page=29) |
| [IV. Timing and arithmetic](guide/timing.md) | Use delays to count, test for zero and compare two lengths. | [49](https://rule30.computer/rule30-computer.pdf#page=49) |
| [V. Growing storage](guide/storage.md) | Recover old records after a reset and watch a growing word trigger a stop signal. | [75](https://rule30.computer/rule30-computer.pdf#page=75) |
| [VI. Scans and transformations](guide/scans.md) | Add numbers of any width and follow cyclic tag programs. | [113](https://rule30.computer/rule30-computer.pdf#page=113) |
| [VII. Paths to universality](guide/universality.md) | Compare five approaches and the proof each still needs. | [144](https://rule30.computer/rule30-computer.pdf#page=144) |

<a name="what-is-proved"></a>

[Browse the circuit directory](guide/circuits.md) ·
[What is proved](guide/proofs.md) ·
[Research plan](PROOF_PLAN.md)

## Quick start

[Open the simulator](https://rule30.computer/) or extract the
[offline lab](https://rule30.computer/rule30-lab.zip) and open the HTML
file. To run from a checkout, serve the site at [localhost:3000](http://localhost:3000/).

```sh
python3 -m http.server 3000 --directory docs
```

[Build and verify](guide/build.md) · [Search for circuits](guide/search.md) ·
[Audit the Lean proofs](tests/Audit.lean) · [Rebuild the paper and recording](paper/README.md)
