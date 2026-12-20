# A two-phase program store with one release command

Choose any two finite successor states X and Y of the original
[five-rule FIFO](../../forward_loom_bobbin/fifo/README.md). Each
specifies the entire ordered queue of high residues and its write
cursor. Load one page encoding both states. Without a pulse the page
runs forever, switching between two binary tapes of equal length. It
reconstructs its original bits every second sweep.

A **single extra high at index 23**, counted from zero, selects the
current page. Six sweeps later the FIFO is exactly X on the even page
or Y on the odd page. Every subsequent sweep follows this chosen
state. The pulse position works for every pair of queues.

[Storage and decoding proof](../../../Rule30/BobbinLogicReturn.lean) ·
[Binary port and continuations](../../../Rule30/BobbinLogicReturnPort.lean) ·
[Generated release](../../../Rule30/BobbinLogicReturnSignal.lean)

## Two ways to start

* **Ordinary input.** Put a signal prefix of depth n before the same
  page. Start with residue 3 and replace every 3 by 333033, n times.
  A zero stays zero. Each sweep removes one level, leaving the
  entering phase of the page at zero. At sweep n the queue begins
  with exactly one 3 before the stored page. That command moves the
  write cursor to 1. The page then decodes into X for even n and Y
  for odd n at sweep n+6. The tape drains exactly when the selected
  state does. No edit is involved.
* **Diagnostic.** Compare each regenerated page with the same tape
  bearing a high at index 23. The pulse follows five zero residues
  which disappear during decoding. This makes the two alternatives
  available at the same address on every return. The quiet run
  does not introduce such a pulse on its own.

## Why decoding works

Each bit of the [steering word](../../../Rule30/ForwardLoomBobbinDrive.lean)
for X occupies 40 residues, all from 0, 1 and 2. The second bank
holds the steering word for Y with 1 and 2 exchanged. Cursor zero
exchanges 1 and 2 on every sweep. At cursor one each active 40-residue
word produces one 3 or one 2 in five sweeps. The other bank vanishes.
The cursor returns to one after every word on each of these sweeps,
so arbitrary strings concatenate. The sixth sweep uses the 3s to
advance the write cursor and the 2s to print the selected state.

The phase choice can therefore steer actual source exhaustion. The
example below puts the empty state at cursor 1 on one page and a
permanently circulating pair at cursor 0 on the other. The page
occupies 2,225 binary cells. The prefix encodes a finite delay and
is consumed. Decoding also consumes the page. A mechanism that
regenerates such a page after a useful state change remains open,
as do universality and a general physical Rule 30 alarm.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return
lake build Rule30.BobbinLogicReturnSignal
```
