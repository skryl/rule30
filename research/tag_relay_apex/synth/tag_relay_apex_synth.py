"""Permutation synthesis using only the western-spin Apex return."""

from research.tag_relay_apex.overview import tag_relay_apex_return as primary

# One spin count per hexadecimal digit, in execution order. Each row
# contains the encodings for b = a+1, ..., 15. No search at run time.
IDLE = "117500117500"
WORDS = (
    ("e02f412209a80bfb0151b271500099c153b21150580c10625266253f78200621150580c1"
     "a41173230101404325b313618205266253f778205266253fa734937e1757854251f8b600"
     "21150580c106c1062115058064811e0123f8"),
    ("a815d78123496253f7820526153b2500099cf782052662530b64527d271596f4d1d64530"
     "b64527d2715050b64527d2710094c6c1caa31005c2b7bb56b313614043252500099c153b"
     "10bfb0151b2732f2bf410426"),
    ("230101a41173628758056c6481409da200d905b9173c337058056c6462871173230101a4"
     "173c337005b9bfb0151b2710235a5253ed6564527d27150b7bb561005c2b53b2500099c1"
     "0123f864811e"),
    ("2f2bf41042630099c153b2506ec387263187580c1062115025b313614043101a41173230"
     "23f864811e01a130e8c09657412209a8e02f27d27150b6451a411732301051b2710bfb01"),
    ("66253f78205211e7be2788a2361404325b3151f8b6008542d981409da200205266253f78"
     "815d7812349af412209a8e0265235a5253ed372a89721f543b2500099c15"),
    ("53f782052662a133cb2524df4325b3136140d7812349a815632f2bf41042f8b600854251"
     "3c337005b91715d7812349a8f44428e5a8541e0123f86481"),
    ("2632f2bf410473230101a411ae716d20802a8e02f412209a04325b313614b2710bfb0151"
     "527d27150b647150b64527d2150b64527d27"),
    ("0580c106211509da200d98140101a411732300099c153b25253f7820526601a411732301"
     "c337005b9173640e322bcb68"),
    ("5b31361404325b9173c33700173230101a4130101a4117321042632f2bf41404325b3136"
     "042632f2bf41"),
    "7005b9173c33209a8e02f41227150b64527dc64628758056d27150b645270854251f8b60",
    "60a46245e55a54251f8b60084c6c1caa300900854251f8b69173c337005b",
    "811e0123f86473c337005b9110621150580c325b31361404",
    "41173230101ab9173c33700531361404325b",
    "3ed65235a5250c1062115058",
    "3230101a4117",
)
PADS = ("0215", "1136", "1328", "1125", "0507", "0177", "0011", "0472")


def exchange(a, b):
    """Exactly twelve returns interchange a and b while fixing the rest."""
    if a not in range(16) or b not in range(16):
        raise ValueError("expected two phases in 0..15")
    if a > b:
        a, b = b, a
    key = IDLE if a == b else WORDS[a][12*(b-a-1):12*(b-a)]
    return tuple(int(c, 16) for c in key)


def action(word, phase):
    for k in word:
        phase = primary.turn(k, phase)
    return phase


def fill(spins):
    """Realize an even budget with a 24-return identity."""
    if spins < 90 or spins % 2:
        raise ValueError("need an even spin budget of at least 90")
    word = tuple(map(int, PADS[spins % 16 // 2])) * 6
    return (word[0]+spins-sum(word),) + word[1:]


def compile(table):
    """Compile a permutation to exactly 204 returns on a two-valued clock."""
    table = tuple(table)
    if sorted(table) != list(range(16)):
        raise ValueError("expected a permutation on 0..15")
    word = ()
    for i, dst in enumerate(table[:15]):
        word += exchange(action(word, i), dst)
    spins = sum(word)
    return word + fill(1366+spins % 2-spins)


def duration(word):
    return sum(map(primary.period, word))


if __name__ == "__main__":
    for table in (tuple(range(16)), tuple(range(1, 16))+(0,)):
        word = compile(table)
        assert tuple(action(word, i) for i in range(16)) == table
        print(len(word), sum(word), duration(word), table)
