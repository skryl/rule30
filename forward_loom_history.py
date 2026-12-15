"""Check the shared placement arithmetic for injective Rule 30 histories."""


def adjust(z, width):
    """Lift the solution of z+143*a=0 modulo successive powers of two."""
    if min(z, width) < 0:
        raise ValueError("negative bias or width")
    a = 0
    for k in range(width):
        if ((z+143*a) >> k) & 1:
            a += 1 << k
    return a


def index(length, bias, operand):
    if length <= 0 or not 0 <= operand <= length or bias < 0:
        raise ValueError("invalid input dimensions")
    padding = adjust((bias >> 1)+(1 << length), length+1)
    return padding+(operand << (length+1))


def label(length, bias, operand):
    return bias+286*index(length, bias, operand)


def recover(value, bias_at_length):
    """An unsigned label, or its residue to precision 3*(length+3)."""
    if value < 2:
        raise ValueError("missing length digit")
    half = value >> 1
    n = (half & -half).bit_length()-1
    bias = bias_at_length(n)
    delta = (value-label(n, bias, 0)) % (1 << (3*(n+3)))
    count, check = divmod(delta, 286 << (n+1))
    if check or count > n:
        raise ValueError("invalid operand")
    return n, count
