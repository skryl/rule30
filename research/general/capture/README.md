# Stationary capture of generated candidates

The same eight cells at sites −6 through 1 detect the pattern
`00101011` on every instance. Once a positive result arrives, the
pattern first appears at the specified tick and repeats every 17 ticks
forever. A negative result leaves it absent at **every** tick. There is
no change to the row during a run.

Three useful results share this readout.

* A 36-cell adapter reads a single exposed bit of any prescribed
  right-moving source. The source continues to run.
* A recurrent generator enumerates pairs. A physical comparison
  checks each pair against two supplied bits. A fixed detector
  answers whether any of the first zero through four pairs matched.
* A larger construction generates tuples of arbitrary even width.
  One further register accumulates the parity of a selected relation
  over a run of arbitrary finite length. The relation family can
  distinguish any two different tuples of the same width.

Compile `Rule30.CaptureLoops` for all three results. The theorems
below are in `Rule30.Capture`.

## A short run

    python3 -m research capture 10
    python3 -m research capture 11
    python3 -m research capture 01 --offset 2 --count 3 --loops 1

The first two examples generate 00 and 10. The target 10 is present
and the first pulses occur at 18401, 18418 and 18435. The target 11
is absent. The script checks every physical tick in the detector cone
through the requested final pulse. It also runs a separate diagnostic
continuation with just one cell inverted at the capture tick. This
reverses the detector outcome.

The short source starts from a phase of the five cells obtained by
running a single 1 in position four, with zeroes to its right. It
generates the cycle 00, 10, 01, 11, up to the supplied starting
offset. In its moving frame the two input bits are A and B. Its
register D obeys

    A' = NOT A
    B' = B XOR A
    D' = D XOR (B OR A).

D holds exactly on 00. Each requested pair has a unique place in
the four-step cycle. A fixed lag of 0, 1, 2 or 3 shifts the physical
comparison to the requested pair. The lag depends on the target,
independently of the offset. The initial phase is adjusted by either
zero or four to set the initial register polarity without changing any
candidate. The one changing register then records the match count
modulo two. No pair repeats in the first four steps, so parity is
exactly existence on that interval. Eight extra steps preserve the
result, and any number of these loops may be included.

`Fast.Test.comparison` identifies the physical register change on
every tick. `Fast.Test.capture` gives the exact detector condition.
`Fast.encoded` gives a fixed-period encoding with a zero right tail.

## Capturing an arbitrary exposed bit

`install x h a` preserves every cell at and to the right of the
chosen moving boundary, for all future times. On that side the
source x can be arbitrary. A pulse reports whether the exposed
cell at time h equals the requested bit a.

Let m = 4(h+15)+4+a, interpreting a as 0 or 1. At time h the
boundary is at site 22+110m. Its left neighbor is the end of a
common 36-cell word. In low-site-first packing the word is
`0x77a33874`. With the exposed bit appended, 15 ticks produce one
of the two canonical packet states at site 1+110m. This holds for
both values and **every** right continuation. The response time is

    first = h + 15 + 216m + 21.

The receiver uses the packet runway and trit latch. `CaptureBridge`
checks the 37-cell transition with the guaranteed-prefix calculation.
`CapturePreload` reconstructs the receiver's initial cells from its
required state at capture. The recurrence consults the first two
source cells at earlier times only. The general initialization may
therefore require simulating the boundary through h−1. At the capture
tick every receiver cell is identical for all sources with the same
h and a. `source`, `independent`, `fires` and `sensitivity` prove
the preservation, common receiver, exact schedule and one-cell test.

`Blind.location` goes further for a NOR experiment. For any prescribed
positive latency the four initial rows agree everywhere except the
two input positions. The same receiver, installed before the inputs
are known, announces precisely the 00 input. See `Blind.capture`.

## The recurrent generator

    python3 -m research wide_capture --program 11 --mode operations --pair 10
    python3 -m research wide_capture --program 11 --mode operations --depth 1 --separate 1000 1111
    python3 -m research wide_capture --program 01 --depth 2 --count 64 --loops 2

These commands run the actual Rule 30 source, verify the register
changes and predict the readout using the proved receiver schedule.
They omit the large receiver simulation. The short examples above run
the entire detector cone.

The program and the higher memory are the same construction as
[TAPPED_FLOW.md](../tapped_flow/README.md). The prefix executes on each
round. A candidate consists either of the further raw taps or of
the ensuing operation decisions, interleaving destination and delay.
The first w bits take all 2^w values in order without repetition.
A probe at the next higher digit uses the raw register D, which
complements after 2^w rounds. Installing the probe retains exactly
the suffix of the orbit needed for those operations. More distant
cells on the left hold the receiver. The detector does not supervise
an infinite array beyond the chosen width.

For pairs, the register change over four successive rounds has odd
weight because D complements after four. Exactly one of the four
changes differs from the other three. The fixed lag makes that
exception correspond to the requested pair. The receiver reads D
after the specified number of trials plus the lag and optional whole
eight-round loops. `Scan.Query.compare` works on every round,
`operations` identifies the live decisions, and `capture` gives the
answer with the stationary pulse schedule. `Scan.encoded_capture`
uses the 816-cell latch tail and the ruler's 20-cell right tail.

For a larger even width, let G be the sequence of raw register
values on the reference clock. If the tuple u occurs at position r
modulo 2^w, the relation at lag l is

    test(l,u) = G(r+l) XOR G(r+l+1).

The sequential inverse of the triangular code computes r from u.
The lag is supplied once. The physical change of the register
computes this relation indefinitely as the words pass. The phase
is initially adjusted by zero or 2^w to clear the accumulator,
leaving the entire tuple sequence unchanged. `Wide.Job.generated_word`,
`unique`, `compare`, `accumulation`, `capture` and `Wide.encoded`
give the source, parity and fixed detector results.

Two distinct tuples cannot give the same response at every lag.
Such a coincidence would force G to have a positive period less
than 2^(w+1), contradicting the complement at 2^w. Thus a finite
search among the 2^w lags distinguishes any specified pair of
different words. `Wide.Job.select` proves this separation property.
The family need not contain every Boolean function.

A complete cycle complements the accumulated result. Two complete
cycles restore it. `Wide.Job.pause` and `later` prove the effect of
delaying capture by any number of such double cycles. The generator
keeps running after the detector starts reporting.

## Scope

The phase and receiver size depend on a finite query and a prescribed
capture horizon. Calibration of the lag for a large word can require
an entire period of the generator. Rewinding the general receiver
uses the earlier source boundary trace. The construction proves a
physical comparison and continuing detector response after a bounded
search. It does not provide an unknown-time halt detector, general
predicate evaluation, or an unbounded existential search.
