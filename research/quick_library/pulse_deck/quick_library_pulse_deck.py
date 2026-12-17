"""Read two stored values, then select a pair arbitrarily far down a tape."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.general.orbits import orbits
from research.quick_library.pulse.quick_library_pulse import evolve
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row

PERIOD = 104
CODES = {
    "00": 0x063F021F6E4ABFBCF55309EEA1,
    "01": 0x2664C9A35AE40A36C9902F00EE,
    "10": 0x9E786F515B6D507364BBD58803,
    "11": 0x06F8D18F3670A1FE1C4BC0BF6E,
    "probe": 0x0BFAD8D984EA69F4602E960837,
}
TAGS = (0xAA1, 0x555)
CLOCK = 0x278C7AA5D9D839CBDE27
MARK = bits(CODES["probe"], PERIOD) + bits(TAGS[1], 13)
START_MEMORY = 58330


def load(address, memory):
    if address not in (0, 1) or memory < 0:
        raise ValueError("expected one bit and a natural memory word")
    return TAGS[address] | (memory << 13)


def register(word):
    if word < 0 or word & 8191 not in TAGS:
        raise ValueError("invalid register prefix")
    return TAGS.index(word & 8191)


def advance(card, word):
    if card not in CODES:
        raise ValueError("unknown card")
    register(word)
    return evolve((word << PERIOD) | CODES[card], PERIOD)


def sense(word):
    """The actual physical sample at tick 12, site 12."""
    return evolve((word << PERIOD) | CODES["probe"], 12) >> 104 & 1


def response(memory):
    return sense(load(0, memory))


@lru_cache(maxsize=5)
def _rays(card):
    """Two right-moving rays. Bit t holds the cell at tick t."""
    z = (TAGS[0] << PERIOD) | CODES[card]
    a = b = 0
    for t in range(PERIOD):
        a |= (z & 1) << t
        b |= (z >> 1 & 1) << t
        z ^= (z >> 1) | (z >> 2)
    return a, b


def validate():
    """Check both possible new upper bits at every prefix extension."""
    for card, address in product(CODES, (0, 1)):
        width = PERIOD + 17
        states = {((load(address, x) << PERIOD) | CODES[card], 0) for x in range(16)}
        a, b = _rays(card)
        for t in range(PERIOD):
            new = set()
            for z, d in states:
                assert z & 1 == a >> t & 1 and z >> 1 & 1 == b >> t & 1
                if card == "probe":
                    if t == 12:
                        d = z >> 104 & 1
                    v = (1-address) & d
                else:
                    if t == 8:
                        assert (z >> 106 & 1, z >> 88 & 1, z >> 86 & 1) == (
                            address, int(card[0]), int(card[1]))
                    v = int(card[address])
                    if t == 11:
                        assert z >> 95 & 1 == v
                if t == 26:
                    assert z % (1 << 78) == CLOCK
                    mid = z >> 78
                    assert mid >> 2 & 1 == v == mid >> (6 if mid >> 7 & 1 else 8) & 1
                    if card != "probe":
                        assert mid >> 6 & 7 == int(card[0]+str(address)+card[1], 2)
                if t == 91:
                    assert z >> 15 & 1 == 1-v
                for upper in (0, 1):
                    x = z | (upper << width)
                    new.add(((x ^ ((x >> 1) | (x >> 2))) % (1 << (width-1)), d))
            width -= 1
            states = new
        for z, d in states:
            v = (1-address) & d if card == "probe" else int(card[address])
            assert register(z) == v


def _emit(card, rail):
    """Invert one card by taking suffix XORs along complete rays."""
    a, b = _rays(card)
    full = (1 << PERIOD)-1
    for x in rail:
        z = a | b
        for shift in (1, 2, 4, 8, 16, 32, 64):
            z ^= z >> shift
        a, b = z ^ (full if x else 0), a
        yield a & 1


@lru_cache(maxsize=32)
def _left(cards):
    if any(c not in CODES for c in cards):
        raise ValueError("expected a list of 00, 01, 10, 11 or probe cards")
    rail = []
    for card in reversed(cards):
        # The old alternating exterior resumes after 624 more cells.
        rail.extend([1, 0] * 260)
        rail = [int(x) for x in bits(CODES[card], PERIOD)[::-1]] + list(_emit(card, rail))
    return "".join(map(str, reversed(rail)))


def row(cards, word):
    register(word)
    left = _left(tuple(cards))
    return Row(left + bits(word, word.bit_length()), -len(left), "10", "0")


def replay(cards, word, *, backend="auto", extra=104):
    """Replay an ordinary finite tape, including every detector tick."""
    if extra < 0:
        raise ValueError("expected a nonnegative extra tick count")
    seed = row(cards, word)
    expected, hits = {}, []
    for k, card in enumerate(cards):
        t = PERIOD*k
        label = register(word)
        text = bits(CODES[card], PERIOD) + bits(word, word.bit_length()+8)
        expected[t, -PERIOD, len(text)] = text
        if card == "probe":
            if label:
                hits.append(t)
            d = sense(word)
            v = (1-label) & d
            assert v == ((1-label) & response(word >> 13))
            expected[t+12, 12, 1] = str(d)
        else:
            v = int(card[label])
            for site, val in ((10, str(label)), (-8, card[0]), (-10, card[1])):
                expected[t+8, site, 1] = val
            expected[t+11, 2, 1] = str(v)
            expected[t+26, 6, 3] = card[1]+str(label)+card[0]
        expected[t+26, -78, 78] = bits(CLOCK, 78)
        expected[t+26, 2, 1] = str(v)
        expected[t+91, 2, 1] = str(1-v)
        new = advance(card, word)
        assert register(new) == v and new.bit_length() == word.bit_length()+PERIOD
        word = new
    stop = PERIOD*len(cards)
    text = "01"*52 + bits(word, word.bit_length()+8)
    expected[stop, -PERIOD, len(text)] = text
    expected[stop+extra, -PERIOD, PERIOD] = "01"*52
    checks = [(t, -PERIOD, len(MARK)) for t in range(stop+extra+1)]
    windows = sorted(list(expected)+checks)
    engine, actual = orbits.sample(seed, windows, backend)
    reports = []
    for key, raw in zip(windows, actual):
        if key in expected:
            assert raw == expected[key], (key, raw[:125], expected[key][:125])
        elif raw == MARK:
            reports.append(key[0])
    assert reports == hits, (reports, hits)
    return engine, reports


def plan(first, tests, last):
    if (first not in CODES or last not in CODES or "probe" in (first, last)
            or set(tests)-{"0", "1"}):
        raise ValueError("expected two binary pairs and a bit string")
    return [first, "00", "probe", "probe", *("0"+x for x in tests), last, "probe"]


def read(address, first, tests, last, *, backend="auto", diagnostic=False):
    cards = plan(first, tests, last)
    word = load(address, START_MEMORY)
    engine, reports = replay(cards, word, backend=backend)
    selected, other = int(first[address]), int(first[1-address])
    saved = advance(first, word)
    clear = advance("00", saved)
    again = advance("probe", clear)
    assert (register(saved), register(clear), register(again)) == (selected, 0, other)
    assert response(again >> 13) == selected and sense(again) == (selected | other)
    if diagnostic:
        # Separate initializations at tick 312. Only the 13 register cells change.
        for v in (0, 1):
            changed = load(v, again >> 13)
            assert register(advance("probe", changed)) == ((1-v) & selected)
            replay(cards[3:], changed, backend=backend)
    pick = int(not other and selected and "0" not in tests)
    out = int(last[pick])
    assert reports == ([312] if other else []) + ([104*(5+len(tests))] if out else [])
    return engine, pick, out, reports


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("first", help="initial pair such as 10")
    cli.add_argument("tests", help="intervening binary data")
    cli.add_argument("last", help="distant pair such as 01")
    cli.add_argument("--address", type=int, choices=(0, 1), default=0)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--diagnostic", action="store_true")
    args = cli.parse_args()
    engine, pick, out, reports = read(args.address, args.first, args.tests, args.last,
                                      backend=args.backend, diagnostic=args.diagnostic)
    print(f"{engine}, distant address {pick}, value {out}, reports at ticks {reports}")
