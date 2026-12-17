# Starting the one-cell reader at any tick

A listener can join a running Rule 30 orbit at **any ordinary tick** r with empty memory. It can discard the entire earlier trace. The [Solo clock](../slate/README.md) still needs the absolute tick to select the site. After joining, the finite listener consumes one raw bit every tick. It needs neither r nor any later tick number, program counter or packet timing input.

[Fresh.cm2 and Fresh.twinCM](../../../Rule30/TrackFlagFreshResult.lean) cover both complete eight-phase two-counter compilers, with either the original packet checker or its smaller packed implementation. Write \(X\) for the compiled finite patch on blank tails, \(b\) for the fixed interpreter's strobe exponent, and

\[
  f_r(t)=\operatorname{run}(X,r+t)\bigl(\operatorname{Solo.address}(b,r+t)\bigr).
\]

For **every** start r and local cutoff C,

\[
  \bigl(\exists t>C,\;\operatorname{Fresh.hit}(c,f_r,t)\bigr)
  \quad\Longleftrightarrow\quad
  \text{the source machine terminates}.
\]

Choose the checker c as `Fresh.solo _` or `Fresh.pocket _`. [Fresh.noExtra](../../../Rule30/TrackFlagFreshTiming.lean) rules out spurious reports from the very first sample, including local tick zero. [Fresh.synchronized](../../../Rule30/TrackFlagFreshTiming.lean) proves a stronger statement than eventual success. For every input and start time there is a finite local time after which **every** output bit agrees with the uninterrupted Solo reader at the same physical tick. This holds even for a computation that runs forever.

A listener may miss early reports while synchronizing. The proof supplies no short bound on that wait. Resetting the receiver at every sample loses its memory. The result permits late startup and repeated restarts followed by uninterrupted listening, with no guarantee for an infinite sequence of short listening windows. The clock and receiver remain external. No cell or update of Rule 30 is modified.

## Why cold startup needs a latch

[Solo](../../../Rule30/TrackFlagSoloReader.lean) and [Pocket](../../../Rule30/TrackFlagPocketReader.lean) alone assume that their first delivered bit begins a packet. A fresh listener may arrive anywhere in a 16-bit packet. Without a boundary check this can cause an incorrect positive.

For example, take the cyclic tag table with sole appendant 001 and initial word 1. Its words repeat 1, 001, 01, 1. The candidate square with rows 1, empty, empty, empty matches the input and is delivered. Begin the unguarded receivers at slot 9, with slots numbered from zero. Both report incorrectly on slot 24 in the [reduced replay](../../../tests/python/track_flag/test_track_flag_fresh.py). The fresh receivers stay silent.

The [additional latch](../../../Rule30/TrackFlagFreshLatch.lean) has ten waiting states. It solves the problem on the same path.

1. The [cold marker](../../../Rule30/TrackFlagFreshFront.lean) passes exactly the matching trials whose physical opening starts at or after r. Missing the start of one marker skips that trial. The reader then sees an unbroken suffix of the delivered bits.
2. Wait for ten consecutive **delivered** ones. Each packet starts with four zeros. The old-tail digit in a first packet is even because the first row is the true input. [Fresh.tenth](../../../Rule30/TrackFlagFreshPacket.lean) proves that the tenth consecutive one can only occur on bit 16 of a packet.
3. Begin at the next packet in the failed state. The [checker](../../../Rule30/TrackFlagFreshEngine.lean) cannot report until a genuine first-packet flag resets its state. All earlier partial comparisons are then irrelevant.

A synchronizing string always arrives. The clock proposes all raw squares, including malformed histories. For \(n\ge3\) large enough for the input w, let \(R=8^n\) and propose the integer \(B(w)+R(63+7R)\), where \(B\) is the Queue encoding. Its first row matches w. The first packet of the second row has value 1023, ending in ten ones. [Fresh.offered](../../../Rule30/TrackFlagFreshWitness.lean) places such a block arbitrarily late, independently of termination. A subsequent matching block supplies a reset, [restoring exact agreement](../../../Rule30/TrackFlagFreshAcquire.lean).

## Memory

| Receiver | First interpreter | Twin interpreter |
|---|---:|---:|
| Solo from tick zero | 92 bits | 81 bits |
| [Fresh with Solo checker](../../../Rule30/TrackFlagFreshBound.lean) | 89 bits | 78 bits |
| [Pocket from tick zero](../../../Rule30/TrackFlagPocketBound.lean) | 74 bits | 63 bits |
| [Fresh with Pocket checker](../../../Rule30/TrackFlagFreshBound.lean) | 74 bits | 63 bits |

These are verified upper bounds on mutable state. They exclude the very large fixed read-only rule table and the external clock.

The [marker and three-tick delay](../../../Rule30/TrackFlagPocketDelay.lean) together need 46 states. Immediately after the marker fires its internal state is known, so seven extra states store progress through the next two samples and the pending read. Both fresh versions use this control.

The [packed checker](../../../Rule30/TrackFlagPocketCore.lean) represents a failed comparison by one state, an exhausted appendant by the next phase, and a pending appendant by one cursor among all fixed rule positions. Its source determines the next phase. If L is the sum of all eight rule lengths, there are \(9+L\) cursor states. The [partial packet](../../../Rule30/TrackFlagPocketPrefix.lean) has four single-state positions during the leading zeros, then \(1+2+\cdots+2^{11}\) prefixes, for 4099 states. The complete fresh detector therefore admits an injective packing into

\[
    46\bigl(10+4099(9+L)\bigr)
\]

states. [Fresh.bound](../../../Rule30/TrackFlagFreshBound.lean) uses \(L\le 55653601027071032\) for the first interpreter and \(L\le32985373999160\) for the twin.

## Replay and checks

```sh
lake build Rule30.TrackFlagFreshResult
python -m unittest discover -s tests -p test_track_flag_pocket.py -v
python -m unittest discover -s tests -p test_track_flag_fresh.py -v
```

[FreshPocket](track_flag_fresh.py) carries a single integer initialized to zero. For a fixed program, each call `state, report = listener.step(state, bit)` advances it by one ordinary sample. [FreshSolo](track_flag_fresh.py) uses `listener.read(bit)`.

The [Pocket tests](../../../tests/python/track_flag/test_track_flag_pocket.py) explore the reachable marker product, all 4099 prefixes and every 12-bit packet on several small tables. The [fresh-start tests](../../../tests/python/track_flag/test_track_flag_fresh.py) cover ordinary finite traces and reduced matched blocks, every payload phase, all tick positions of a critical opening, divergent and terminating examples, and the unguarded false positive above. Reduced blocks omit coasts and shorten proved quiet bands. They retain all receiver state across windows. The full ordinary-time claims come from the Lean proofs.
