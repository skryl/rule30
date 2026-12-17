"""Generate additive corrections for the discrepancy descent proof.

The kernel independently checks each local inequality. This computation
only finds suitable small integer tables.
"""
from research.moving.link_angle.moving_link_angle_table import search


def correction(bounds, direction, rate):
    intervals = [None]*533
    for p, pair in enumerate(bounds):
        intervals[53*p % 533] = pair
    # For a given tick displacement -z, rank drops by 53-(41*z)%53
    # or that amount plus 53. A same-time drop of 53 is always
    # included, making the smaller drop sufficient here.
    values = [0]*53
    for _ in range(6):
        for u, v in intervals:
            values.append(max(values[(41*z) % 53-53]+direction*z
                              for z in range(-v, u+1)))
    prices = [533*x-rate*i for i, x in enumerate(values[-533:])]
    return [x-min(prices) for x in prices]


def constants(bounds):
    for name, direction, rate, width in (("backCost", 1, 305, 19), ("aheadCost", -1, 172, 18)):
        costs = correction(bounds, direction, rate)
        if max(costs) >= 1 << width:
            raise ValueError("packed correction overflow")
        data = sum(x << (width*i) for i, x in enumerate(costs))
        yield f"def {name} (q : Nat) := ({hex(data)} >>> ({width}*(q%533)))%{1 << width}"


if __name__ == "__main__":
    for line in constants([search(p)[-1][4:6] for p in range(533)]):
        print(line)
