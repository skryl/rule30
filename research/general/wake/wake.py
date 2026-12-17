"""Replay the five-bit shift register and two gate links in the bit reader."""

import argparse
from dataclasses import dataclass
from functools import cache

from research.general.packets.relay import Machine, evolve, loss, machines, packed
from research.general.rule30.rule30 import binary


BIT = machines()["bit"]
WIDTH, TICKS = BIT.width, BIT.ticks
DEPTH, LENGTH = 5, 245
NAMES = ("hold", "set")
PACKETS = tuple(packed(BIT.packet(c)) for c in NAMES)
MASK = (1 << LENGTH) - 1
# At tick +10 relative to a checkpoint, sample j+10+TAPS[f].
# Truth table f has bit 2*a+b for the older and newer input bits a and b.
TAPS = (71, 66, 80, 57, 77, 56, 61, 51, 55, 60, 58, 69, 64, 59, 65, 72)


@dataclass(frozen=True)
class Link:
    """Times and physical sites relative to a single reader checkpoint."""
    gate: int
    source_tick: int
    source_site: int
    result_tick: int
    result_site: int


NAND = Link(7, 10, 61, 161, 40)
RIGHT = Link(13, 11, 60, 179, 62)


def codebook():
    """Construct the words directly from five warm-up and five data packets."""
    def push(x, c):
        return evolve((x << WIDTH) | PACKETS[c], TICKS) & MASK

    seed = BIT.seed(1, ["hold"]*DEPTH)
    row = evolve(packed(seed.data), DEPTH*TICKS) & MASK
    words = [row]
    for _ in range(DEPTH):
        words = [push(x, c) for x in words for c in range(2)]
    assert row == words[0]
    return words


CODES = codebook()


def bank():
    """Return the proposed machine for relay.Machine.verify()."""
    words = [f"{x:0{LENGTH}b}"[::-1] for x in CODES]
    commands = {
        name: (BIT.commands[name][0], [(2*s+c) % len(words) for s in range(len(words))])
        for c, name in enumerate(NAMES)
    }
    return Machine(WIDTH, TICKS, words, commands)


def lean_codes():
    """Regenerate the numeric cases of Rule30.Packet.Wake.code."""
    return "\n".join(f'  | {i if i < len(CODES)-1 else "_"} => 0x{x:x}'
                     for i, x in enumerate(CODES))


def verify_link(link, pair, state, c):
    """Test both values of the source cell without changing any other cell."""
    # The pair starts at j-WIDTH and its packed origin moves +1 each tick.
    source = WIDTH + link.source_site - link.source_tick
    result = WIDTH + link.result_site - link.result_tick
    assert 0 <= result <= source < WIDTH + LENGTH
    assert source <= result + 2*(link.result_tick-link.source_tick)
    assert result + 1 + 2*link.result_tick <= WIDTH + LENGTH
    mid = evolve(pair, link.source_tick)
    assert mid >> source & 1 == link.gate >> (state % 4) & 1
    for b in (0, 1):
        forced = (mid & ~(1 << source)) | (b << source)
        # The ordinary reader still reports one at the next checkpoint.
        assert evolve(forced, TICKS-link.source_tick) & 2047 == packed(BIT.states[1])
        value = evolve(forced, link.result_tick-link.source_tick) >> result & 1
        assert value == link.gate >> (2*b+c) & 1


def verify():
    """Check every state and input, including arbitrary right continuations."""
    assert len({x >> 11 for x in CODES}) == 1 << DEPTH
    bank().verify()
    for s, x in enumerate(CODES):
        assert x & 2047 == packed(BIT.states[1])
        row = evolve(x, 10)
        for f, i in enumerate(TAPS):
            assert row >> i & 1 == f >> (s % 4) & 1
        for c, p in enumerate(PACKETS):
            pair = (x << WIDTH) | p
            for link in (NAND, RIGHT):
                verify_link(link, pair, s, c)


def replay(bits):
    """Read checkpoints from one physical orbit, including the final hold.

    The ordinary seed has a blank right half-line. Keeping only its finite
    patch is exact here because each packed site reads itself and two sites
    farther right. The extra hold agrees with the periodic left background.
    """
    names = ["hold"]*DEPTH + [NAMES[int(c)] for c in binary(bits)] + ["hold"]
    seed = BIT.seed(1, names)
    x = evolve(packed(seed.data), DEPTH*TICKS)
    lookup = {word: s for s, word in enumerate(CODES)}
    for n in range(len(bits)+1):
        k = n+DEPTH
        q = x >> (-k*WIDTH-seed.start)
        state = lookup[q & MASK]
        visible = BIT.states.index(f"{q & 2047:011b}"[::-1])
        gate_row = evolve(q, 10)
        gates = tuple(gate_row >> i & 1 for i in TAPS)
        pair = x >> (-(k+1)*WIDTH-seed.start)
        samples = {}
        for name, link in (("nand", NAND), ("right", RIGHT)):
            source = WIDTH + link.source_site - link.source_tick
            result = WIDTH + link.result_site - link.result_tick
            samples[name] = evolve(pair, link.source_tick) >> source & 1
            samples[name+"_result"] = evolve(pair, link.result_tick) >> result & 1
        yield dict(tick=k*TICKS, site=k*BIT.shift, visible=visible, state=state,
                   history=f"{state:0{DEPTH}b}", gates=gates, next=names[k], **samples)
        x = evolve(x, TICKS)


def archive(bits):
    """Only the final block to the right of the ordinary register, at +10."""
    names = ["hold"]*DEPTH + [NAMES[int(c)] for c in binary(bits)]
    seed = BIT.seed(1, names)
    row = evolve(packed(seed.data), len(names)*TICKS+10) >> 11
    return f"{row:0{len(names)*WIDTH}b}"[::-1]


@cache
def _inverse_bytes():
    """Reconstruct eight sites given the two restored bits to their right."""
    table = bytearray(1024)
    for pair in range(4):
        for x in range(256):
            observed = evolve(x | (pair << 8), 1) & 255
            table[observed | (pair << 8)] = x
    return table


def pop(block):
    """Recover the previous block with 156 right-to-left inverse scans."""
    if len(binary(block)) % WIDTH or len(block) <= DEPTH*WIDTH:
        raise ValueError("expected a complete archive with at least one data packet")
    n = len(block)-WIDTH
    data = bytearray(packed(block[WIDTH:]).to_bytes((n+7)//8, "little"))
    table = _inverse_bytes()
    for _ in range(TICKS):
        context = 0
        for i in reversed(range(len(data))):
            data[i] = table[context | data[i]]
            context = (data[i] & 3) << 8
    return f'{int.from_bytes(data, "little"):0{n}b}'[::-1]


def history(block):
    """Decode all previous gate banks, newest first, with no program input."""
    if len(binary(block)) % WIDTH or len(block) < DEPTH*WIDTH:
        raise ValueError("expected a complete archive")
    while True:
        yield tuple(int(block[i-11]) for i in TAPS)
        if len(block) == DEPTH*WIDTH:
            break
        block = pop(block)


# Tested widths of the observed word, including the ordinary 11-cell register.
# This independent Python search uses more than one word per logical history.
SIZES = {5: 245, 6: 301, 7: 371, 8: 437, 9: 528, 10: 581,
         11: 646, 12: 718, 13: 790}


@cache
def _loss(last, ticks):
    """Exact worst-case loss over every possible right extension of 2*ticks cells."""
    width = 2*ticks
    mask = (1 << width)-1
    base = evolve(last, ticks)
    delta = 0
    for tail in range(1 << width):
        delta |= (evolve(last | (tail << width), ticks) ^ base) & mask
    return width+1-(delta & -delta).bit_length() if delta else 0


def _refine(pair, width):
    """Try all partitions into one to four ticks, keeping the best valid prefix."""
    lengths = [0]*(TICKS+1)
    lengths[0] = width
    for t in range(TICKS):
        n = lengths[t]
        for d in range(1, min(4, TICKS-t)+1):
            last = (pair >> (n-2*d)) & ((1 << (2*d))-1)
            lengths[t+d] = max(lengths[t+d], n-_loss(last, d))
        pair = evolve(pair, 1)
    return lengths[-1]


def forgetting(edges):
    """Least d for which every d-symbol suffix erases the prior physical word.

    At depth zero equality means identical words. At depth d+1 two words
    agree if their successors agree at depth d under both possible inputs.
    The partitions only merge, so a fixed partition with multiple classes
    rules out any finite bound.
    """
    labels = {x: i for i, x in enumerate(edges)}
    count, delay = len(edges), 0
    while count > 1:
        groups = {}
        labels = {x: groups.setdefault((labels[a], labels[b]), len(groups))
                  for x, (a, b) in edges.items()}
        if len(groups) == count:
            return None
        count, delay = len(groups), delay+1
    return delay


def scale(depth):
    """Check a finite transition graph for an exact depth-bit rolling history."""
    size = SIZES[depth]
    mask = (1 << size)-1
    visible = packed(BIT.states[1])
    x = visible
    for warm in range(size):
        # Retain the full right context until we reach a certified word.
        y = evolve((x << WIDTH) | PACKETS[0], TICKS)
        if y & mask == x & mask:
            x &= mask
            break
        x = y
    else:
        raise ValueError("warm-up did not settle")

    # Label each physical word by its recent history. Conflicting labels,
    # an uncertain output bit or a changed visible register invalidate it.
    seen = {x: 0}
    todo = [x]
    edges = {}
    while todo:
        x = todo.pop()
        edges[x] = []
        for c, p in enumerate(PACKETS):
            start = (x << WIDTH) | p
            y, n = start, size+WIDTH
            for _ in range(TICKS//3):
                n -= loss((y >> (n-6)) & 63)
                y = evolve(y, 3)
            if n < size and _refine(start, size+WIDTH) < size:
                raise ValueError("right continuation could affect a register cell")
            y &= mask
            edges[x].append(y)
            label = (2*seen[x]+c) % (1 << depth)
            if y & 2047 != visible:
                raise ValueError("ordinary register changed")
            if y not in seen:
                seen[y] = label
                todo.append(y)
            elif seen[y] != label:
                raise ValueError("ambiguous history")
    return warm, seen, forgetting(edges)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", type=binary, default="0011010111100011")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--scale", type=int, choices=SIZES, help="verify a larger rolling register")
    mode.add_argument("--archive", action="store_true", help="decode all banks from the final block")
    mode.add_argument("--code", action="store_true", help="print the Lean code table")
    mode.add_argument("--verify", action="store_true", help="check every transition and link")
    args = parser.parse_args()
    if args.code:
        print(lean_codes())
    elif args.scale:
        warm, table, delay = scale(args.scale)
        print(f"{warm} holds, {SIZES[args.scale]} sites, {len(table)} physical words, "
              f"{len(set(table.values()))} distinct histories.")
        print(f"The shortest length at which every common suffix erases prior state is {delay}.")
    elif args.archive:
        block = archive(args.bits)
        print(f"Decoding {len(block)} sites, newest bank first")
        print("  k  gates 0 to 15     latest bit")
        for k, gates in enumerate(history(block)):
            index = len(block)//WIDTH - DEPTH - k
            latest = gates[10] if index else "-"
            print(f"{index:3d}  {''.join(map(str, gates))}  {latest}")
    elif args.verify:
        verify()
        print("Verified 32 words, 64 shifts, 16 simultaneous gates and both causal links.")
    else:
        print(" tick   site  bit  history  next   NAND→out  right→out")
        for row in replay(args.bits):
            print("{tick:5d} {site:6d}    {visible}    {history}  {next:4}     "
                  "{nand}→{nand_result}        {right}→{right_result}".format(**row))
