"""Reconstruct the four western strips from endpoint-pair targets.

These constants are used to synthesize the patch once. During an
ordinary replay all observed endpoint pairs evolve inside Rule 30.
"""

# u and v encode 20 low-end-first pairs apiece for the two short transfers.
# The pair at tick j is (site -2, site -1) in coordinates moving west.
PAIRS = (
    ((0, 0x8A408614C8), (0, 0)),
    ((0x3838C0000, 0x978B3D6C44), (0x3838C0000, 0xDC00000008)),
)


def strip(first, second):
    schedule = first | (second << 40)
    target = [0]*80
    for j in reversed(range(40)):
        cells = [(schedule >> (2*j+1)) & 1, (schedule >> (2*j)) & 1]
        for i in range(78):
            cells.append(target[i] ^ (cells[i] | cells[i+1]))
        target = cells
    return int("".join(map(str, target)), 2)


def derive():
    return tuple(tuple(strip(u, v) for u, v in line) for line in PAIRS)


if __name__ == "__main__":
    for line in derive():
        print(*map(hex, line))
