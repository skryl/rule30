"""Read unlabelled gaps or every twentieth literal head of an external clock."""
from itertools import pairwise


def intervals(dates):
    """Yield the first command of each pair, reported after the second gap."""
    memory = 0
    for j, (a, b) in enumerate(pairwise(dates)):
        if b <= a:
            raise ValueError("command dates must increase")
        bit = (b-a) % 7 == 1
        if bit and memory & (1 << 19):
            yield j-20
        memory = ((memory << 1) | bit) & ((1 << 20)-1)


def heads(bits):
    """Only the command-zero grid is tested. Save one previous sample."""
    last = False
    for j, bit in enumerate(bits):
        if j % 20:
            continue
        if bit == "1" and last:
            yield j-20
        last = bit == "1"
