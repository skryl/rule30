"""Checks for the Dovetail numerical writer and appointment disclosures."""

from research.double_relay_bobbin_track.post_dovetail.double_relay_bobbin_track_post_dovetail import _advance, miniature, tile
from research.general.rule30.rule30 import Row, binary


def store(n, stop, supply=""):
    """Pack stage n and the committed prefix, including the marker."""
    if not 0 <= n <= stop:
        raise ValueError("stage must lie in the committed horizon")
    data = int(tile(stop, supply, "").data, 2)
    width = 923 + stop
    return (1 << (2 * width)) + (n << width) + data


def restore(z, east=""):
    width = (z.bit_length() - 1) // 2
    if width < 923 or z >> (2 * width) != 1:
        raise ValueError("invalid field length")
    mask = (1 << width) - 1
    n, patch = (z >> width) & mask, z & mask
    if n > width - 923 or patch.bit_length() != width:
        raise ValueError("invalid stage or missing marker")
    return n, Row(format(patch, "b") + binary(east), 38 - width)


def invert(scale, receipt):
    """Use a promised Reader appointment. No western bits enter here."""
    if scale <= 0 or scale % 8045 == 0 or receipt < 0:
        raise ValueError("unsupported scale or receipt")
    b = (receipt + 64360 * 126) // (64361 * scale)
    residues = [scale * i % 8045 for i in range(4)]
    q = b + residues.index((receipt - scale * b) % 8045)
    date = q * scale
    hops, rem = divmod(receipt - date, 64360)
    gap = date - hops - 126
    if rem or not 0 < gap <= 3 * scale or hops <= 0:
        raise ValueError("invalid receipt geometry")
    count = q - 70 * gap
    half = count - 2 - (70 if count % 8 < 4 else 105)
    if half <= 0:
        raise ValueError("empty or malformed queue")
    word = []
    while half:
        half, d = divmod(half, 8)
        if d not in (2, 3):
            raise ValueError("malformed octal digit")
        word.append(str(d - 2))
    return date, hops, "".join(word)


def check(word):
    row = tile(0, "010110101001101", word)
    for cmd in miniature(word):
        scale = 4 << (3 * cmd.rank + 1)
        receipt = cmd.tick + 64360 * (cmd.site - 164)
        date, hops, queue = invert(scale, receipt)
        band = int(row.data[::-1], 2) >> (cmd.tap - row.start)
        span = 2 * scale
        # The verified full cycle on this moving band permits exact skips.
        if _advance(band, span) != band:
            raise AssertionError("invalid early echo span")
        for m in range(1, 36):
            t = cmd.tick - m * span
            if t < 0 or _advance(band, t % span) & 1 != cmd.raw:
                raise AssertionError("missing raw echo")
        if (date, hops, int(queue[0])) != (cmd.tick, cmd.site - 164, cmd.raw):
            raise AssertionError("wrong recovered command")
        yield scale, receipt, queue


if __name__ == "__main__":
    for initial in ("01", "11"):
        print(initial, *check(initial))
