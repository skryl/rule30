"""One monitored pair and one moving record point, independent of the rank."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot as slot
from research.general.orbits.orbits import sample


PATTERN = "1100000001000"


class Reader:
    """Locations move in physical coordinates. The replay supplies a camera strip."""

    def __init__(self):
        self.pair = self.record = None
        self.crossed = self.rest = False

    def tick(self, edge, line, initial=False):
        if self.record is not None:
            self.record += 1
        if self.pair is not None:
            self.pair -= 1
        elif self.rest:
            self.rest = False
            return None
        elif not initial and line.endswith(PATTERN):
            self.pair = edge
            self.crossed = False
        else:
            return None

        index = len(line)-len(PATTERN)+self.pair-edge
        if index < 0:
            raise ValueError("increase the replay camera width")
        west, east = line[index:index+2]
        if west == east == "1":
            self.crossed |= self.record in (self.pair, self.pair+1)
            return None

        fall = self.pair + int(east == "0")
        alarm = fall == self.record
        if self.record is None or self.crossed or (east == "1" and self.pair+1 == self.record):
            self.record = fall
        self.pair = None
        self.rest = True
        return fall, alarm


def replay(bits, final_tick, width=30, backend="auto"):
    if final_tick < 1 or width < 2:
        raise ValueError("provide a positive duration and a camera strip")
    row = slot.tape(bits)
    probes = ((t, t-26-width, width+len(PATTERN)) for t in range(final_tick+1))
    name, rows = sample(row, probes, backend)
    observer = Reader()
    checks, alarms = [], []
    for t, line in enumerate(rows):
        edge = t-26
        result = observer.tick(edge, line, initial=t == 0)
        if result is not None:
            site, alarm = result
            if alarm:
                alarms.append(t)
            # Audit the decisions independently using the actual spatial order.
            d = edge-site
            top = max((e for _, e in checks), default=0)
            if alarm != (d == top) or edge-observer.record != max(d, top):
                raise AssertionError(("record", t, d, top, alarm))
            checks.append((t, d))
    return name, checks, alarms


def separation(d, k, backend="auto"):
    """For a skipped depth d, k is the first index with generated depth above d."""
    if k < 1 or d < 2:
        raise ValueError("expected a gap after a generated depth")
    target = (8192 << (k+1)) + (d+1)//2
    width = d+18
    name, reference, quiet = replay("", target+1, width, backend)
    _, events, alarms = replay("0"*(d-1)+"1", target+1, width, backend)
    if quiet or alarms != [target]:
        raise AssertionError(("alarm", d, k, target, quiet, alarms))
    if events[:-1] == reference[:-1] or events[-1] != (target, d):
        raise AssertionError(("branch", events, reference))
    n = 1 << (k-1)
    a, b = map(lambda bits: slot.reads(bits, 2*n+1, width, backend)[1],
               ("", "0"*(d-1)+"1"))
    if a[1:n] != b[1:n] or a[n][0] != d-1 or b[n] != (d-1, 1-a[n][1]):
        raise AssertionError(("comparison", d, a, b))
    if a[2*n][0] <= d or b[2*n][0] != d:
        raise AssertionError(("selection", d, a, b))
    return name, a[n], b[n], a[2*n][0], b[2*n][0], alarms


if __name__ == "__main__":
    for depth, rank in ((9, 2), (11, 3), (13, 4)):
        print(depth, rank, separation(depth, rank), flush=True)
