"""Check the saved bridge inputs against the register and its static plate."""
from pathlib import Path
from research.general.lamp_stop.carrier29_pair import field

folder = Path(__file__).resolve().parent
idle, f0, f1, f2 = (folder / "qregps").read_text().split()


def stream(incoming, flip):
    x = 136+(3 << 8)
    result = []
    for t, q in enumerate(incoming):
        if flip and t == 8:
            x ^= 1 << 10
        if t >= 8:
            result.append(str(min(2, x >> 9)))
        x = (x ^ ((x << 1) | (x << 2) | ((1 << int(q))-1))) % 2048
    return "".join(result)


inputs = [stream(f2, False), stream(idle, True), stream(idle, False), stream(f2, True)]
assert inputs == (folder / "qto.in").read_text().split()
assert [stream(v, b) for v in (f0, f1) for b in (False, True)] == (folder / "qextras").read_text().split()
assert field("01111", 25)[::-1] == (folder / "qportword").read_text().strip()
for i, end in enumerate(("21212121212200",)*2 + ("12202122121202020",)*2):
    path = (folder / f"qport{i}").read_text().splitlines()
    assert sum(int(row.split()[0]) for row in path) == 199
    assert path[0].split()[1][148:].startswith(end)
print("Stored 199-ray bridge fixtures match")
