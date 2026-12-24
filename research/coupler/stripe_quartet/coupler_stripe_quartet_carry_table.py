"""Finite upper bounds for runs of equal and opposite written targets."""

from research.coupler.stripe_quartet.coupler_stripe_quartet_table import step


def six(s, q):
    x = step(s & 31, q)
    b = ((s >> 3) ^ ((s >> 4) | (s >> 5))) & 1
    return x | (b << 5)


def ranks():
    score = {(s, t): 0 for s in range(64) for t in range(64)}
    for _ in range(13):
        new = {}
        for s, t in score:
            turns = ((six(s, q), six(t, 1-q)) for q in range(2))
            new[s, t] = max((1+score[u, v] for u, v in turns
                             if ((u ^ v ^ s ^ t) & 32) == 0), default=0)
        if new == score:
            return score
        score = new
    raise AssertionError("cyclic path")


def lean():
    score = ranks()
    print("import Rule30.CouplerStripeQuartetCarryPair")
    print()
    print("/-! Candidate ranks for pairs of actual five-bit states and two targets. -/")
    print("namespace Rule30.WriteChain.Quartet")
    print()
    print("def depth : Depth")
    for a in range(2):
        for b in range(2):
            v = sum(score[i+32*a, j+32*b] << (4*(32*i+j))
                    for i in range(32) for j in range(32))
            print(f"  | {str(bool(a)).lower()}, {str(bool(b)).lower()} => {v:#x}")
    print()
    print("end Rule30.WriteChain.Quartet")


if __name__ == "__main__":
    lean()
