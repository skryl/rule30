# A returned tape supplies the second cyclic tag append

A single forward Rule 30 row gives the complete tape and phase after
**two** cyclic tag steps. This includes a second append using the
length and head of the new tape. `Tag.Return.fixed` covers every
nonempty initial configuration of the project's fixed eight-rule
source. `Tag.Return.stepsTwo` applies to any cyclic tag program.

The [earlier reader](TWIN_GATED_BUNDLE_CHAIN_TAG_READER.md) gave the
second decision and a short halt test. Here the timing of the first
output also selects a command on periodic stock that contributes the
second payload to an observable unary front.

## First step and return address

Use the [original tape code](TWIN_GATED_BUNDLE_CHAIN_TAG.md), with
the head low and a terminal one. Let m be the number of rules,
D = 2m and M = 2D. Write b for the first head, r for its phase and
L for the length of its tail. Use z = m b + r. The encoding puts this
digit after the scaled numerical tail in the initial dividend.

If the first step produces tape t, the first bank's output is

```text
k = D C(t) + z
I = G k + C(t)
J = 0
```

G is a slot size chosen from the program and L. The first bank uses
scale GD + 1. Its divider returns the scaled tail. Its payment adds
the scaled first appendant contribution plus Gz. `Return.delivered`
proves these counts for an arbitrary continuation. Neither t nor its
length is an argument to the loader.

## The physical second command

The west side repeats M slots forever. Each has 2G records of the
programmable division chain. All presets are zero except for one
reset to G in the first half. Its position w lies from zero through
G − 1. The rear starts at zero.

* At the midpoint, the front has gained w + 1 and the rear holds w + 1.
* At the end, the front has gained exactly G and the rear is zero.
* All slots have the same width and duration. The midpoint has
  the same width and duration within every slot.

The sample at the start of slot j tests the front at index
2Gj + floor(j/D). The front holds I + Gj there. All these samples
are high up to the first low at j = k. At its actual Rule 30
coordinates the test uses

```text
tick = 15 B + 30,870 G j + 15 floor(j/D)
site = tick + 408 − 45,279 G j
```

B is the compiled front bias. An empty first output is exactly k < M.
Otherwise t = c · v. For the active slot s = k mod M,

```text
floor(k/M) = C(v)
s = D c + z
length(v) = L + b length(rule[r]) − 1
```

Thus s identifies both heads and the old phase. Its table entry
uses the corresponding new tail length and the next phase. If the
usual second append payment is A, its reset position is w = 2A + 1 − c.
This operation adds the actual command to the front. In particular,

```text
C(t) + w + 1 = 2 (C(v) + A + 1)
```

To put the whole read after the trigger, use the same slot again
after floor(k/D) full periods. Set j = k + M floor(k/D). Read index a at

```text
tick = 15 B + 30,840 G j + 15,990 G + 15 (Gk + Gj + 2(a + 1))
site = tick + 408 − 45,279 G j − 23,483 G
```

The first low occurs at a = C(second tape). In particular a = 1
is low exactly when the second tape is empty. The actual next phase
is encoded by the active slot. The proof includes the absorbing
empty case and makes no assumption about cells beyond the first low.

## Verification

```sh
make preload_fast orbit_fast
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_tag_return
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return 0 1
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return 1 1
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnCompact
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnFixed
```

The small unit tests check the arithmetic, record order, clock and
geometry. The separate slow AVX-512 runs use one-symbol input `1`
and one rule. They query all possible slot and output windows in one
unmodified forward evolution per row. `Return.compact` covers that
loader. Times are absolute ticks of each row.

| Rule | Patch | West period | First low slot | Trigger tick | Output code | Output low tick |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 999,310 | 543,348 | 5 | 1,265,955 | 1 | 2,054,475 |
| 1 | 1,774,249 | 905,580 | 7 | 2,505,960 | 3 | 4,437,285 |

## Scope

The physical program runs every slot. The first low identifies
which slot carries the answer. The observation schedule uses the
elapsed slot number. The trigger is a sampled property and does
not switch on the record with an intervention. All data and stock
are placed before time zero. The left period depends on the program
and original tail length, and the right exterior is zero.

The patch is extremely large for the eight-rule source. Its result
is symbolic. A repeating simulation still needs a mechanism to
handle arbitrary later length changes and an unambiguous halt
signal for the complete execution.
