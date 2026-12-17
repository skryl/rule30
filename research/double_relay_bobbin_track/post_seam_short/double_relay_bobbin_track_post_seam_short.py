"""The fixed-site departure from the ordinary courier timing column.

The homogeneous comparison uses a finite second hop. Its 64,361 cells
cover the column through receipt + 14,520. No eventual period is guessed.
"""
from dataclasses import dataclass

from research.double_relay_bobbin_track.post_resume.double_relay_bobbin_track_post_resume import fixture
from research.general.orbits.orbits import sample
from research.tag_relay_apex.beat.tag_relay_apex_beat import SITE, baseline
from research.track_chime.courier.track_chime_courier import period, prepare


@dataclass(frozen=True)
class Flight:
    launch: int
    receipt: int
    aperture: str
    command: str
    edit: int
    pulse: int
    matched_ticks: int


def replay(appendant="101", backend="auto"):
    """Compare the unmodified flight, a longer supply and one initial flip."""
    p, x = fixture(appendant, prepare(1, 0, backend))
    _, y = fixture(appendant, prepare(2, 0, backend))
    launch = p.tick+1
    receipt = launch+period(0)
    landing = receipt+482
    alarm = landing+14038
    pin = SITE-alarm
    # For this fixture k = 1. Check the three western cells, the whole
    # five-cell aperture, the delivered command and all earlier samples.
    points = [(s, j, 1) for s, j, _ in p.prior]
    points += [(launch, 158, 8), (receipt, 160, 5)]
    points += [(t, SITE, 1) for t in range(landing, alarm+1)]

    def run(row, flip=None):
        _, samples = sample(row, points, backend, flip=flip)
        return samples[:-14039], "".join(samples[-14039:])

    before, ordinary = run(x)
    extra, longer = run(y)
    changed, edited = run(x, (0, pin))
    if before != extra or before != changed:
        raise AssertionError("a prior command, launch or receipt changed")
    expected = "".join(str(baseline(t)) for t in range(14039))
    if edited != expected or longer != expected:
        raise AssertionError("continuing supply or one-pin correction")
    if ordinary != expected[:-1]+"1" or expected[-1] != "0":
        raise AssertionError("first departure from the stationary reference")
    aperture = before[-2][3:]
    if before[-1] != "0110"+str(int(aperture[2]) & int(aperture[4])):
        raise AssertionError("masked command")
    return Flight(launch, receipt, aperture, before[-1], pin, alarm, len(expected)-1)


if __name__ == "__main__":
    for code in ("0001", "001", "1001", "101"):
        print(code, replay(code))
