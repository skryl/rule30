"""Release on the actual append of an unmarked generated selector."""

from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.lift.forward_loom_lift import lift
from research.forward_loom.offset.forward_loom_offset import BLOCK, raw
from research.general.sparse_tag.sparse_tag import D, E, U

TOKENS = {"U": U, "D": D, "E": E}


def schedule(length):
    """Chronological length fixes the post-write launch and the later head."""
    if length <= 0 or length % 56:
        raise ValueError("expected a positive multiple of 56")
    count = length//28
    depth = (count & -count).bit_length()-1
    total = ((count >> depth)-3)//2
    if total < 0:
        raise ValueError("expected an odd factor of at least three")
    m, n = (total+1)//2, total//2
    reference = raw(depth, m, n, 1)
    xs = BLOCK*m+"D"+BLOCK*n+"U"
    suffix = "".join(TOKENS[a] for a in lift(1, xs+"E"))
    prior = 2*length-28*(len(xs)+4)
    post = prior+36
    head = post+56*total+62
    payload = "0"*6+suffix+D+D+U
    age = launch(3*post, payload)-launch(0, reference)
    return post, head, age


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int, help="at least one spaced pass")
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    if args.depth < 1:
        parser.error("depth must be positive")
    w = raw(args.depth, args.m, args.n, 0)
    i, j, z = schedule(len(w))
    print("posting", i, "future head", j, "tap", 3*j+1, "strobe bits", z.bit_length())
