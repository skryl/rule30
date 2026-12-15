# A NAND write selects a distant cell

The first [PORT_WRITE](PORT_WRITE.md) gate computes `W = NAND(A, B)`.
At a later tick, **one fixed site reports C when W is 1 and D when W
is 0**. All four inputs are individual cells of the initial row.
The gap between the gate and the two records can be arbitrarily long.
A 48-state receiver watches only site 21, beginning at tick zero.

The [Lean proof](Rule30/PortRemote.lean) covers every positive multiple
of 8,192 and every continuation beyond the packet. A separate
[one-cell intervention](Rule30/PortRemoteEdit.lean) changes which
record is read. The ordinary runs use no interventions.

## Try the two choices

```sh
python3 port_remote.py 0010 --certify
python3 port_remote.py 1110
python3 port_remote.py 0010 --flip
python3 port_remote.py 1101 --multiple 13 --payload 10010
python3 -m unittest discover -s tests -p test_port_remote.py
lake build Rule30.PortRemote
```

With the default gap, C and D are at sites 8,207 and 8,208.
The first 1 at site 21 arrives at tick 8,184. The receiver waits
45 ticks, reads site 21 at tick 8,229 and retains that answer.

| ABCD | Tick 14, site −8,193 | Tick 8,206, site −1 | Tick 8,229, site 21 |
| --- | ---: | ---: | ---: |
| 0010 | 1 | 1 | 1 |
| 1110 | 0 | 0 | 0 |
| 0010, flip just after tick 14 | 1 | 0 | 0 |

The [receiver](Rule30/PortRemoteStation.lean) has a waiting state,
45 countdown states and two answer states. It receives no clock,
distance, address or start command. The [replay](port_remote.py)
also inspects the write and its return to verify the computation.

## Layout

Take `n = 8192 k` with positive k. Use the original repeating gate
controller and translate the entire row left by n. The initial
program site 0 now lies at −n. The following table gives the
translated positions. Sites increase to the right.

| Sites | Contents |
| --- | --- |
| Through −n | Original [controller](Rule30/PortWriteGateLeft.lean) |
| 1−n through 9−n | `A1111100B`, so the gate operands R, S, T are A, 0, B |
| 10−n | 1 |
| 11−n through n+12 | Zeros |
| n+13 through n+58 | 46 low-first bits of `915 + 4 C + 8 D` |
| From n+59 | Any payload followed by zeros |

Changing A, B, C or D alters only the corresponding initial cell.
The controller runs its usual 14-tick cycle throughout. The return at
site −1 is a copy moving to the right, separate from the original
gate head moving to the left. Choosing k divisible by 13 preserves
even the absolute phase of the controller's periodic left background.

## Why every delay works

The [cone proof](Rule30/PortRemoteCone.lean) follows two disjoint
regions to tick n. Each contains part of the 75-site interval
from −16 through 58 needed to predict site 21 another 37 ticks later.

* In a frame moving right, the gate end evolves by
  `H(x) = x XOR ((x >> 1) OR (x >> 2))`. Its 29 low bits begin as
  `z = 0x154bb + ((0x23e + A + 256 B) << 17)`. The blank gap
  supplies enough zeros for n steps. Lean checks that 8,192
  applications of H restore z in all four cases.
* In a frame moving left, the first 46 packet bits evolve by
  `L(x) = ((x << 2) XOR (x OR (x << 1))) mod 2^46`. The four
  packets agree with their own values at ticks 128 and 136.
  Thus at tick n the packet is exactly its tick-128 word.
  Its leading 1 reaches the previously blank site 21 at tick n−8.

Join the two words at tick n. After 14 more steps the 47 remaining
cells start at −2. Their second bit is W. The next 23 steps give
the selected record at 21. Lean checks all sixteen cases.

## Does the early write matter?

Set A and B to zero. In a diagnostic copy of the run, invert only
site −1−n immediately after tick 14. For all four choices of C and D,
the latched function changes from C to D.

The rightmost difference moves right exactly one site per tick.
It reaches −1 at tick n+14 and no cell farther right has changed.
One additional site, −2, lies in the remaining output cone. The
modified near word `H^14(z) XOR 2` also returns after 8,192 ticks.
This proves that site −2 agrees with the ordinary run. The last 23
steps therefore see exactly the flipped address in their 47 cells.

The two addresses are adjacent and their distance is prepared at
launch. This first layout gives one selection. The next layout
makes its result take part in further physical writes.

## Use a distant record to choose the next write

The [second layout](Rule30/PortRemoteRelay.lean) links a remote
selection to **any finite sequence of [two-bit conditional
writes](WATCH_HEAD_MUX.md)**. It uses a finite patch between two
blank backgrounds. Its four input sites are literal, as before.
The list of pairs is compiled independently of these inputs.

Run the following examples with the same three pairs.

```sh
python3 port_remote.py 0010 --pairs 10 11 00
python3 port_remote.py 0010 --pairs 10 11 00 --flip
python3 port_remote.py 0010 --pairs 10 11 00 --flip-answer
python3 port_remote.py 0010 --pairs 10 11 00 --flip-record 0 B
python3 port_remote.py 0010 --pairs 10 11 00 --flip-record 0 A
```

In this layout a 1 at the first NAND write selects **the complement
of D**, and a 0 selects **the complement of C**. Call this result P.
For ABCD = 0010 the ordinary run picks P = 1, so its first command
changes the second cell of 10 to 1. The next command gets its
address directly from that just-written cell.

| Write tick | Address | Pair before | Pair after | Address sent |
| --- | ---: | --- | --- | ---: |
| N+110 | 1 | 10 | 11 | 1 |
| N+126 | 1 | 11 | 10 | 0 |
| N+142 | 0 | 00 | 10 | 1 |

The delay N in this example is `2^108`. The Python replay skips the
first N ticks by the proved return and packet formulas. It then
evolves the collision and writes by ordinary Rule 30. The tests
also run the full post-arrival cones under different exterior
continuations. The short selector above is simulated from tick zero.

### Seed and delay

For m commands let `w = 1 + 24 m` and `N = 2^(69+13 m)`. This
sufficient delay follows from the [moving-frame period
bound](Rule30/RayPeriod.lean). The 125+24m sites fit in 63+12m
pairs, and 63+12m is less than 2^(6+m). The Python function `relay_layout`
returns two packed integers, N and their placement through a
random-access row. No allocation scales with the gap. Integer bits
below are low-first.

| Sites | Contents |
| --- | --- |
| −N−112−w through −N−113 | w compiled bits |
| −N−112 through −N−1 | Seven instructions, `0xaa5d9a4ceb7522d18701be34f047` |
| −N through 11−N | `0xc3e + A + 256 B` |
| 12−N through N+11 | 2N zeros |
| N+12 through N+84 | `264 + 2 C + 4 D` in 73 bits |
| Elsewhere | Zeros |

The compiler targets the last 24m negative sites of the standard
[command tape](Rule30/WatchHeadMuxTape.lean) followed by one zero.
It inverts 98 steps of H from right to left, keeping the 112
instruction bits fixed. In one inverse step, solve
`old[i] = new[i] XOR (old[i+1] OR old[i+2])`.
A [strip certificate](Rule30/Crossing/Strip.lean) proves that
these 98 ticks deliver the target for every right-hand input.

Up to tick N, the gap separates the near region from the incoming
packet. The right-moving near word of length 124+w returns exactly
at N. The left-moving 73-bit word returns from tick 128 to tick
136, so its tick-N value is known too. Their meeting supplies the
197 sites from −112 through 84 needed to compute site −14
another 98 ticks later.

| Tick | Site | Bit |
| --- | ---: | --- |
| 14 | −N−2 | W = NAND(A, B) |
| N−25 | −14 | First 1 on this column |
| N+14 | −2 | W |
| N+98 | −15 | 0 |
| N+98 | −14 | P = 1−D if W, otherwise 1−C |

The first pulse thus precedes the address by exactly 123 ticks.
The address launches the chain without an observer or an external
intervention.

### Physical writes and controls

For zero-based command i, put `T = N + 98 + 16 i`.
Let X, Y denote the old pair and p the current address. A 0
changes X, a 1 changes Y. The other bit stays unchanged.
The [chain proof](Rule30/PortRemoteChain.lean) gives the following
physical sites.

| Tick | X site | Y site | Operation |
| --- | ---: | ---: | --- |
| T | −32−8i | −34−8i | Old bits X and Y |
| T+9 | −23−8i | −25−8i | Same X and Y |
| T+12 | −20−8i | −22−8i | X XOR (1−p) and Y XOR p, with p between them |
| T+16 | | −22−8i | The bit changed at T+12 becomes the next address |

Separate one-cell diagnostics isolate three dependencies.

* With A=B=0, `--flip` changes the tick-14 write. The
  [edited orbit](Rule30/PortRemoteRelayEdit.lean) starts the same
  command list with 1−C in place of 1−D. The changed near word
  also returns after N ticks. Six remaining instructions protect
  all the prepared commands.
* `--flip-answer` changes only site −14 after tick N+98.
  The first destination reverses, with both old values unchanged.
* `--flip-record 0 B` changes only the just-written second bit
  in the example. The next destination reverses. Changing the
  first bit instead leaves that destination the same.
  `Relay.control_next` proves the corresponding comparison
  after any command with a successor. Even arbitrary replacements
  of the three write sites preserve the whole unread field.

Each command visits a fresh prepared pair. The updated bit is reused
as an address. This gives no general return path to a previously
written pair, unbounded writable storage, or autonomous halt test.
