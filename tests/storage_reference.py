"""Check every displayed window in the readback demos with an independent encoding."""
from functools import cache
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from research.general.actions import actions
from research.general.nand_store import nand_store
from research.general.orbits import orbits
from research.general.phase_memory import phase_memory
from research.general.bank import recurrent_bank
from research.general.ruler import ruler
from research.general.seven import seven
from research.general.rule30.rule30 import Row
from research.general.counted.wire import B


@cache
def branch_prefix():
    from research.general.fork_loop.fork_loop import ForkCompiler
    c = ForkCompiler(30+4*333+640)
    return f"{c.source([], 0):0{c.width}b}"


@cache
def station_wall():
    from research.quad.station import quad_station
    return quad_station.controller(16)


@cache
def radial_wall():
    from research.general.radial_mux import radial_mux
    return radial_mux.controller(15)


@cache
def quad_left(ops, count):
    # Reconstruct the boundary columns from each instruction's 272-bit block.
    from research.quad.command import quad_command as q
    columns = {}
    for op in set(ops):
        x, c, r = q.block(op), 0, 0
        for j in range(272):
            c |= ((x >> (271-j)) & 1) << j
            r |= ((x >> (272-j)) & 1) << j
            x ^= (x >> 1) | (x >> 2)
        columns[op] = (c,r)
    p = tuple(ops[j%len(ops)] for j in range(count+3))
    c, r, west = 0, 0, 0
    for op in reversed(p):
        a, b = columns[op]
        c, r = (c << 272) | a, (r << 272) | b
    width = 272*len(p)
    for _ in range(width):
        west = (west << 1) | (c & 1)
        c, r = (c >> 1) ^ (c | r), c
    assert west >> (width-544) == q.program(p[:2], 1)[0]
    return f"{west:0{width}b}"[::-1]


@cache
def shuttle_wall():
    from research.quad.shuttle import quad_shuttle as q
    n = 3*q.PERIOD + 1
    return f"{q.controller(3):0{n}b}"[::-1]


@cache
def expected(mode, word, state):
    if mode == "stopcell":
        from research.quick_library.steer_word.quick_library_steer_word import seed
        return seed(0x47899649282E86F000000001C5B8 ^ (int(word) << 134))
    if mode == "siren":
        from research.compass.siren.compass_siren import lower_word
        return lower_word()
    if mode == "bell":
        from research.compass_bell.overview.compass_bell import Target, Program, launch
        from research.compass.ring.compass_ring import BASE, clipped
        p = Target(Program(("1", "", "", "")), 1)
        return clipped(BASE, 32*launch(p, 0, 0, "" if word == "-" else word)+1, 512)
    if mode in ("qcycle", "qfirst", "qsieve"):
        from research.watch_head.cycle.watch_head_cycle import install as cycle
        from research.watch_head.first.watch_head_first import install as first
        from research.watch_head.sieve_driven.watch_head_sieve_driven import install as sieve
        return {"qcycle": cycle, "qfirst": first, "qsieve": sieve}[mode]("" if word == "-" else word)
    if mode == "aperture":
        from research.compass_bell.aperture.compass_bell_aperture import encode
        return encode(word)
    if mode in ("qpriority", "qcommon", "qcopy"):
        from research.watch_head_canal.priority.watch_head_canal_priority import install
        from research.watch_head_canal.common.watch_head_canal_common import install as common
        if mode == "qcopy":
            return install(428, word)
        n, tape = word.split("/")
        return (common if mode == "qcommon" else install)(int(n), tape)
    if mode == "qreader":
        from research.compass_queue.overview.compass_queue import Program, encode
        return encode(Program((word, "")), "1")
    if mode == "qspruce":
        from research.hidden_tile.spruce.hidden_tile_spruce import load
        return load(int(word[0]))
    if mode in ("qislands", "qmatch"):
        from research.quick.islands.quick_islands import board, loader
        from research.quick.islands_grove.quick_islands_grove import coded, paired
        tape = word.replace("-", "")
        if mode == "qmatch":
            a, b, *depth = word.split("/")
            tape = coded(int(depth[0]) if depth else 1, paired(a, b))
        full = board(tape)
        # The browser synthesizes only the dependency cone's western strip.
        first = -540-240*(len(loader(tape))+1)
        return Row(full.data[first-full.start:], first)
    if mode == "qalias":
        from research.compass_queue.overview.compass_queue import Board, Program, evolve, header, launch
        # The 512 right-moving rays are closed on their eastern side.
        q = Board(0, header(Program(("10", ""))))
        initial = int(q.header[::-1], 2) << 512
        raw = evolve(initial, q.P*launch(0, word)+1)
        return Row(f"{raw:0{512+len(q.header)}b}"[::-1], -512)
    if mode in ("bitqueue", "nandpair"):
        from research.hidden_tile.holly_apex_socket.hidden_tile_holly_apex_socket import board
        op, count = ("shift", 8) if mode == "bitqueue" else ("gate", 4)
        return board(int(word[::-1], 2), op, count)
    if mode == "repeater":
        from research.forward_loom.retry.forward_loom_retry import panel, packet, PHASE
        kind, gate, *_ = word.split("/")
        west = panel(0, 3, gate, "auto")
        return Row(west+packet(PHASE[kind.lower()]), -len(west))
    if mode == "dyad":
        from research.watch_head_canal.dyad.watch_head_canal_dyad import install
        return install(*map(int, word[:2]))
    if mode == "drain":
        from research.compass_queue.flare_resend_drain.compass_queue_flare_resend_drain import install
        return install(0, word[:3])
    if mode == "miss2":
        from research.compass_queue.flare_resend_limit.compass_queue_flare_resend_limit import install
        return install(0, word.split("/")[0].lower())
    if mode == "flaglink":
        from research.forward_loom_braid.bell110_link.forward_loom_braid_bell110_link import board
        return board(int(word[0]))
    if mode == "qbinary":
        from research.quick_stop.binary.quick_stop_binary import encode
        return encode(word.split("/")[0].replace("-", ""))
    if mode == "qfour":
        from research.quick_stop.four.quick_stop_four import encode
        return encode(word.split("/")[0].replace("-", ""))
    if mode == "qtrigger":
        from research.quick_stop.queue.quick_stop_queue import encode
        return encode(word.split("/")[0].replace("-", ""))
    if mode == "qfree":
        from research.quick_stop.free.quick_stop_free import encode, install, SEED
        if word == "LATE":
            return install()
        if word.startswith("LIVE"):
            return install(SEED)
        return encode(word)
    if mode == "vote":
        from research.hidden_tile.holly_vote.hidden_tile_holly_vote import packet, tables, tape as vote_tape
        bit, code, *_ = word.split("/")
        west = vote_tape(tables(code), "auto")
        return Row(west+packet(int(bit)*7 ^ 4), -len(west))
    if mode == "plane":
        from research.quick_stop.cadence_plane.quick_stop_cadence_plane import seed as board
        from research.quick_stop.overview.quick_stop import PRELUDE, TAIL
        return Row(PRELUDE[::-1]+f"{board(word[:4]):056b}"[::-1], -4, TAIL)
    if mode == "ring110":
        from research.double_relay.reel_four.double_relay_reel_four import start
        return start(word.split("/")[0])
    if mode == "pulse110":
        from research.forward_loom_braid.pulse110.forward_loom_braid_pulse110 import board
        return board(word)
    if mode == "bell110":
        from research.forward_loom_braid.bell110.forward_loom_braid_bell110 import board
        return board(8, start=word.split("/")[0])
    if mode == "strip110":
        from research.double_relay.reel_three.double_relay_reel_three import start
        return start(word.split("/")[0])
    if mode in ("scan110", "fold110", "twice110", "fold2", "atlas110"):
        from research.forward_loom_braid.scan.forward_loom_braid_scan import board as single
        from research.forward_loom_braid.duplex.forward_loom_braid_duplex import board as double
        from research.forward_loom_braid.scan_fold.forward_loom_braid_scan_fold import address
        from research.forward_loom_braid.duplex_fold.forward_loom_braid_duplex_fold import install as both
        from research.forward_loom.atlas.forward_loom_atlas import initial as paired
        bits, _, opt = word.partition("/")
        p = bits if opt == "W" else "0"
        v = Row(bits, -(len(bits)//2), p[::-1], p)
        if mode == "atlas110":
            return paired(bits, [1])
        if mode == "fold2":
            return both(v, len(bits))
        if mode == "twice110":
            return double((orbits.cone(v, v.start-2, v.start) if opt == "W" else "") +
                          bits + orbits.cone(v, v.start+len(bits), v.start+len(bits)+2))
        if mode == "scan110":
            return single(p[-1] + bits + p[0] + "0")
        return single("".join(str(v[address(k)]) for k in range(3+3*len(bits))))
    if mode == "fourtag":
        from research.hidden_tile.holly_four_tag.hidden_tile_holly_four_tag import initial
        return initial(int(word[0]), 5)
    if mode == "station4":
        from research.hidden_tile.holly_four_station.hidden_tile_holly_four_station import NIBBLES, packet, tape
        program = "CNNNN" if word.endswith("/C") else "NNNNN"
        west = tape(program, "auto")
        return Row(west+packet(NIBBLES.index(int(word[:4], 2))), -len(west))
    if mode == "poll":
        from research.watch_head_canal.poll.watch_head_canal_poll import encode
        return encode(word)
    if mode == "rivet":
        from research.compass_bell_seven_sound.rivet_free.compass_bell_aperture_seven_sound_rivet_free import LOUD, MUTE, board, bits
        data = bits(LOUD, 168) if word.startswith("loud") else bits(MUTE, 168) if word=="mute" else word
        return board(data)
    if mode == "taglink":
        from research.watch_head_canal.meter_thirteen_link.watch_head_canal_meter_thirteen_link import seed, COLUMNS
        m = int(word[-1]) if "/" in word and word[-1].isdigit() else 1
        return Row(f"{seed(word[:2]):019b}"[::-1], 533*m+1,
                   "".join(str(c >> 11 & 1) for c in COLUMNS))
    if mode == "scanmeter":
        from research.cyclic.scan_canal.cyclic_scan_canal import seed as scan
        return scan(word.split("/")[0])
    if mode in ("meter", "thirteen"):
        from research.watch_head_canal.overview.watch_head_canal import lay
        from research.watch_head_canal.anthem.watch_head_canal_anthem import POSITIVE, NEGATIVE
        from research.watch_head_canal.meter_vote.watch_head_canal_meter_vote import install as majority
        bits, _, action = word.partition("/")
        if len(bits) == 3:
            return majority(bits)
        extra = int(action) if action.isdecimal() else 0
        n = 11+13*extra if mode == "thirteen" else 25+26*extra
        return lay(n, POSITIVE if bits == "1" else NEGATIVE)
    if mode == "recall85":
        from research.forward_loom.recall.forward_loom_recall import data, prepare, install as compare
        from research.forward_loom.rejoin.forward_loom_rejoin import install as resume
        from research.watch.program.watch_program import WALL
        bit, _, tail = word.removesuffix("/X").partition("/")
        if tail:
            rail = resume(int(bit), tail.replace("-", ""))
            west = "".join(map(str, WALL))
        else:
            rail = compare(prepare(5, 25, 208), data(5, 25, int(bit)), 208)
            west = "10"
        k = len(rail) % len(west)
        return Row("".join(map(str, rail[::-1]))+"0101011", 1-len(rail), west[k:]+west[:k])
    if mode == "cadence":
        from research.quick_stop.cadence.quick_stop_cadence import seed as fitted
        from research.quick_stop.cadence_inputs.quick_stop_cadence_inputs import seed as independent
        from research.quick_stop.overview.quick_stop import PRELUDE, TAIL
        w = word.split("/")[0].replace("-", "")
        bits = independent(w) if len(w) == 4 else fitted(w)
        return Row(PRELUDE[::-1]+f"{bits:056b}"[::-1], -4, TAIL)
    if mode == "exchange":
        from research.quick_stop.overview.quick_stop import PRELUDE, TAIL
        from research.quick_stop.tripwire_exchange.quick_stop_tripwire_exchange import SEED as exchange
        return Row(PRELUDE[::-1]+f"{exchange:080b}"[::-1], -4, TAIL)
    if mode == "repetition":
        from research.watch_head_canal.repetition.watch_head_canal_repetition import install as repeated
        parts = word.split("/")
        n = int(parts[1]) if len(parts) > 1 else 2
        return repeated(parts[0], n, "011101" if len(parts) == 3 else "0")
    if mode == "pairfeed":
        from research.quick_stop.pair_feed.quick_stop_pair_feed import seed as switched
        from research.quick_stop.free.quick_stop_free import install as pair_feed
        return pair_feed(switched(int(word[0]), int(word[1])))
    if mode == "holly":
        from research.hidden_tile.holly_switch.hidden_tile_holly_switch import board, RULES
        return board(word.replace("-", ""), len(RULES))
    if mode == "wheel":
        from research.forward_loom.wheel_run.forward_loom_wheel_run import board
        return board(int(word[0]), int(word[1]))
    if mode == "tripwire":
        from research.quick_stop.overview.quick_stop import PRELUDE, TAIL
        from research.quick_stop.tripwire.quick_stop_tripwire import ORIGIN
        return Row(PRELUDE[::-1]+f"{ORIGIN:080b}"[::-1], -4, TAIL)
    if mode == "forge":
        from research.forward_loom.forge.forward_loom_forge import PERIOD, STRIPS, packed
        w = word.replace("-", "")
        width = len(w)*PERIOD
        start = 28-2*width
        blank = f"{STRIPS[0]:0272b}"
        bits = f"{packed(w, start, start+width-1):0{width}b}"[::-1] if w else ""
        return Row(bits, start, blank, blank[::-1])
    if mode == "triplet":
        from research.quick_stop.triplet.quick_stop_triplet import encode
        if word == "LIMIT":
            from research.quick_stop.overview.quick_stop import PRELUDE, TAIL
            from research.quick_stop.triplet_limit.quick_stop_triplet_limit import WITNESS
            return Row(PRELUDE[::-1]+f"{WITNESS:050b}"[::-1], -4, TAIL)
        return encode(word.split("/")[0].replace("-", ""))
    if mode == "loopback":
        from research.quick_stop.loopback.quick_stop_loopback import encode
        return encode(word.split("/")[0].replace("-", ""))
    if mode == "reel":
        from research.forward_loom.reel.forward_loom_reel import packed
        bits = word.replace("-", "")
        size = 442*(len(bits)+1)
        data = f"{packed(bits, 1-size, 0):0{size}b}"[::-1]
        right = f"{packed(bits, 1, 442):0442b}"[::-1]
        return Row(data, 1-size, right[::-1], right)
    if mode == "qreturn":
        from research.watch_head_canal.overview.watch_head_canal import lay
        from research.watch_head_canal.chime.watch_head_canal_chime import NEGATIVE, POSITIVE
        from research.watch_head_canal.extension.watch_head_canal_extension import install
        hops = word.split("/")[0]
        high = not word.endswith("/0")
        return install(128, high) if hops == "BUILD" else lay(int(hops), POSITIVE if high else NEGATIVE)
    if mode == "qflag":
        from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import SLAB
        data = 0x1AF8786329C ^ {"ZERO": 1 << 32, "RULE": 1 << 39}.get(word, 0)
        return Row(f"{data:041b}"[::-1], 1, f"{SLAB:0533b}")
    if mode in ("qduo", "qneedle"):
        from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import SLAB
        from research.compass_bell_seven_sound.duo.compass_bell_aperture_seven_sound_duo import payload
        from research.watch_head_canal.needle.watch_head_canal_needle import install
        tape = word.split("/")[0].replace("-", "")
        data = f"{payload(tape):039b}" if mode == "qduo" else f"{install(tape):051b}"
        return Row(data[::-1], 1, f"{SLAB:0533b}")
    if mode == "qport":
        from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import SLAB, at_date, pair
        if word.isdigit():
            data, size = at_date(int(word)), 25+13*int(word)
        else:
            m, toggle, *_ = map(int, word.split("/"))
            data, size = pair(m)[toggle], 533*(m+1)+6
        return Row(f"{data:0{size}b}"[::-1], 1, f"{SLAB:0533b}")
    if mode == "qchord":
        if word.isdigit():
            from research.quick_stop.free.quick_stop_free import encode
            from research.quick_stop.free_span.quick_stop_free_span import compile_many
            _, data = next(compile_many([int(word)]))
            return encode(data)
        from research.quick_stop.chord.quick_stop_chord import board, install
        n, i = word.split("/")
        return install(board(int(n)).initial(None if i == "-" else int(i)))
    if mode == "qpocket":
        from research.forward_loom.pocket.forward_loom_pocket import install
        return install(word).row
    if mode == "qstop":
        from research.quick_stop.overview.quick_stop import install
        return install(word.split("/")[0])
    if mode == "qpanel":
        from research.compass_queue.flare_panel.compass_queue_flare_panel import board
        return board(word.split("/")[0].replace("-", ""))
    if mode == "qcut":
        from research.compass_queue.flare_cut.compass_queue_flare_cut import board
        from research.compass_bell.crest_relay.compass_bell_crest_relay import tape
        w = word.split("/")[0]
        return board(tape(w[:-1], w[-1]))
    if mode == "qgrove":
        from research.compass_queue.flare_grove.compass_queue_flare_grove import install
        return install(word.split("/")[0])
    if mode == "qduet":
        from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import encode
        return encode(word.split("/")[0])
    if mode == "qmast":
        from research.hidden_tile.mast.hidden_tile_mast import encode
        tuning, tape = word.split("/")[:2]
        return encode(tuning == "R", *map(int, tape))
    if mode in ("qrunway", "qcanopy", "qrestore", "qendless"):
        tape = word.split("/")[0].replace("-", "")
        if mode == "qrunway":
            from research.compass_queue.flare_runway.compass_queue_flare_runway import encode
            return encode(tape)
        if mode == "qendless":
            from research.compass_queue.flare_runway_live.compass_queue_flare_runway_live import encode
            return encode(tape)
        from research.watch_head_canal.runway_full.watch_head_canal_runway_full import install
        return install(tape, width=36150)[1]
    if mode == "qfork":
        from research.watch_head_canal.fork_full.watch_head_canal_fork_full import install
        r = install(word.split("/")[0])[1]
        return Row(r.data[-14627:], r.start+len(r.data)-14627)
    if mode == "racorn":
        from research.hidden_tile.acorn.hidden_tile_acorn import install, two
        return install(two(*map(int, word)))
    if mode == "bwell":
        from research.compass_bell.seven_spring.compass_bell_aperture_seven_spring import cut
        return cut(word[0], int(word[2]), 9)
    if mode == "bchain2":
        from research.compass_bell.crest_selector_cascade.compass_bell_crest_selector_cascade import encode
        w, ab, cd, *rest = word.split("/")
        return encode(w, *map(int, ab+cd), "".join(rest))
    if mode == "rpair":
        return Row(f"{0x1604073 ^ (int(word) << 2):025b}"[::-1])
    if mode == "qgrow":
        from research.watch_head_canal.lane.watch_head_canal_lane import CARRIER, digits
        from research.watch_head_canal.lane_full.watch_head_canal_lane_full import preview
        width = 78600
        bits = list(preview(1, width).data[:width+21])
        bits[width+17] = word[0]
        bits[width+(12 if word[0] == "1" else 11)] = str(1-int(word[1]))
        r = digits(CARRIER, 36)
        return Row("".join(bits), -width, "0", r[21:]+r[:21])
    if mode == "qretry":
        from research.compass_queue.flare_retry.compass_queue_flare_retry import encode
        n, tape = word.split("/")
        return encode(int(n), tape)
    if mode == "qlane":
        from research.watch_head_canal.lane_full.watch_head_canal_lane_full import preview
        return preview(int(word[0]))
    if mode == "qseed":
        from research.watch_head_canal.dock_seed.watch_head_canal_dock_seed import preview
        return preview("" if word == "-" else word)
    if mode == "qspan":
        from research.compass_queue.flare_span.compass_queue_flare_span import encode
        n, tape = word.split("/")
        return encode(int(n), int(tape[0]))
    if mode == "qfront":
        from research.watch_head_canal.overview.watch_head_canal import WALL
        from research.watch_head_canal.frontier.watch_head_canal_frontier import SEEDS
        phase, n = map(int, word.split("/"))
        j = (phase-1) % 13
        return Row(f"{SEEDS[j]:b}"[::-1], 41*n+1, WALL[41*phase:]+WALL[:41*phase])
    if mode == "rdrum":
        from research.hidden_tile.drum.hidden_tile_drum import seed
        return seed(*map(int, word.split("/")))
    if mode == "rlive":
        from research.hidden_tile.live.hidden_tile_live import preview
        return preview(16, int(word[0]))
    if mode in ("btwist", "btorch"):
        if mode == "btwist":
            from research.compass_bell.seven_twist.compass_bell_aperture_seven_twist import encode, read_time
            r = encode(word.upper())
            end = read_time(len(word))+64
        else:
            from research.compass_bell.seven_torch.compass_bell_aperture_seven_torch import encode, read_time
            bits, k, gate = word.split("/")
            r = encode(bits, int(k), int(gate))
            end = read_time(len(bits), int(k))+96
        return Row(r.data[1-end-552-r.start:], 1-end-552, r.left, r.right)
    if mode == "qecho":
        from research.watch_head_canal.dock_echo.watch_head_canal_dock_echo import install
        return install(word)
    if mode == "qdock":
        from research.watch_head_canal.dock.watch_head_canal_dock import patch
        return patch(word)
    if mode == "qgap":
        from research.watch_head_canal.gap.watch_head_canal_gap import install
        n, bits = word.split("/")
        return install(int(n), bits)
    if mode == "qbeat":
        from research.watch_head_canal.beat.watch_head_canal_beat import encode, series
        bound, mask = word.split("/")
        return encode(series.seed(1, int(bound), mask))
    if mode in ("bocto", "bquint"):
        from research.compass_bell.seven_octo import compass_bell_aperture_seven_octo as octo
        from research.compass_bell.seven_quint import compass_bell_aperture_seven_quint as quint
        n, bits, gate = word.split("/")
        return (octo if mode == "bocto" else quint).encode(
            int(n), *map(int, bits), int(gate, 16))
    if mode == "rrail":
        from research.hidden_tile.rail.hidden_tile_rail import direct
        return direct(int(word[0]))
    if mode == "qcompare":
        from research.watch_head_canal.compare.watch_head_canal_compare import encode
        op, m, n = word.lower().split("/")
        return encode(op, int(m), int(n))
    if mode in ("qsplit", "qpace"):
        from research.watch_head_canal.split import watch_head_canal_split as split
        from research.compass_bell.crest_grid_pace import compass_bell_crest_grid_pace as pace
        run = split if mode == "qsplit" else pace
        return run.encode(run.seed(*map(int, word.split("/"))))
    if mode in ("qdirect", "qchild"):
        from research.watch_head_canal.direct.watch_head_canal_direct import install
        n, tape = word.split("/")
        return install("child" if mode == "qchild" else "prior", int(n), int(tape[-1]))
    if mode == "qswap":
        from research.compass_queue.flare_late_swap.compass_queue_flare_late_swap import encode
        return encode("" if word == "-" else word)
    if mode == "qsync":
        from research.watch_head_canal.sync.watch_head_canal_sync import patch, STRIDE, field, WALL
        cells = patch(word[-1])
        t = -next(iter(cells))
        start = 28-41*(13*(t//STRIDE+1)+5)
        return Row("".join(str(cells.get(i, field(i-20))) for i in range(start, 43)), start, WALL)
    if mode in ("qsum", "qthree"):
        from research.compass_queue.flare_twin import compass_queue_flare_twin as twin
        from research.compass_queue.flare_three import compass_queue_flare_three as three
        bits, ops = word.lower().split("/")
        circuit, ticks = (twin, 20) if mode == "qsum" else (three, 23)
        return circuit.row(ops, *map(int, bits), through=ticks+5434*len(ops)+610)
    if mode == "bglimpse":
        from research.compass_bell.crest_ribbon.compass_bell_crest_ribbon import board
        tape = word.split("/")[-1]
        return board("" if tape == "-" else tape)
    if mode == "bselect":
        from research.compass_bell.seven_feedback.compass_bell_aperture_seven_feedback import encode
        n, op, bits = word.lower().split("/")
        return encode(int(n), *map(int, bits), equal=op == "xnor")
    if mode == "bpair":
        from research.compass_bell.seven_feedback.compass_bell_aperture_seven_pair import encode
        n, gate, _, bits = word.split("/")
        return encode(int(n), int(gate), *map(int, bits))
    if mode == "bdot":
        from research.compass_bell.seven_dot.compass_bell_aperture_seven_dot import dot
        n, bit = word.split("/")
        return dot(int(n), bit == "1")
    if mode == "bedge":
        from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import pulse
        return pulse(int(word))
    if mode in ("bcollide", "bcut"):
        from research.compass_bell.seven_socket.compass_bell_aperture_seven_socket import encode
        n, bits = word.split("/")
        return encode(int(n), *map(int, bits), raw=mode == "bcollide")
    if mode == "qcanal":
        from research.watch_head_canal.overview.watch_head_canal import install
        n, tape = word.split("/")
        return install(int(n), "" if tape == "-" else tape)
    if mode == "qnor":
        from research.compass_queue.flare_nor.compass_queue_flare_nor import encode
        return encode("" if word == "-" else word)
    if mode == "qrearm":
        from research.watch_head.rearm.watch_head_rearm import install, charge
        return install(charge("" if word == "-" else word))
    if mode == "bgrow":
        from research.compass_bell.crest_growth.compass_bell_crest_growth import board
        q, tape = word.split("/")
        return board(int(q), "" if tape == "-" else tape)
    if mode == "sparse":
        from research.general.sparse_tag.sparse_tag import packets
        from research.hidden_tile.balance.hidden_tile_balance import cutoff, install
        data = packets("" if word == "-" else word)
        full = install(data)
        # The browser omits the part of the timing stripe beyond the
        # backwards light cone. Compare the entire remaining patch.
        start = max(full.start, -cutoff(len(data)) - 640)
        return Row(full.data[start - full.start:], start, full.left, full.right)
    if mode == "qtwin":
        from research.watch_head.twin.watch_head_twin import encode, tape
        k, ab = word.split("/")
        return encode(tape(int(k), ab))
    if mode == "qswitch":
        from research.compass_queue.flare_switch.compass_queue_flare_switch import encode
        return encode("" if word == "-" else word)
    if mode == "shutter":
        from research.forward_loom.shutter.forward_loom_shutter import encode
        return encode(9, *map(int, word.split("/")))
    if mode == "brelay":
        from research.compass_bell.crest_relay.compass_bell_crest_relay import board, tape
        return board(tape(word[:-1], word[-1]))
    if mode == "batch":
        from research.compass_bell.batch.compass_bell_batch import packet, schedule
        from research.compass_bell.xor.compass_bell_aperture_xor import encode
        pairs = schedule(packet(pair.split("/") for pair in word.split()))
        return encode(pairs, west=100*sum(p.pad for p in pairs)+660)
    if mode == "bstation":
        from research.compass_bell.crest_station.compass_bell_crest_station import board
        return board(word)
    if mode == "qcontact":
        from research.compass_queue.station.compass_queue_station import Request, bits
        r = Request().history(int(word))
        start = -r.deadline(0)-660
        rail = r.rail(0, r.origin(0)+1-start)
        data = rail[::-1]+bits(r.initial, r.initial.bit_length())
        return Row("".join(map(str, data)), start)
    if mode == "tagmark":
        from research.compass.ring.compass_ring import BASE, launch, clipped
        return clipped(BASE, 32*launch(0, word)+1, 512)
    if mode == "tagqueue":
        from research.compass_queue.overview.compass_queue import encode, Program
        q = encode(Program((("1", "0"), ("0", ""), ("1", "1"))[state]), word)
        return Row(orbits.cone(q, -512, 6), -512)
    if mode == "tide":
        from research.general.tide.tide import reader
        n, bits = word.split("/")
        return reader(int(n), state, bits)
    if mode == "walk":
        from research.watch_head.walk.watch_head_walk import seed
        return seed(32*int(word)+3)
    if mode == "slots":
        from research.watch_head.slots.watch_head_slots import seed
        return seed(0, 0, int(word))
    if mode == "reclaim":
        from research.watch_head.refund.watch_head_refund import seed
        return seed(0, 0, int(word))
    if mode == "threegate":
        from research.general.port_write.port_write import GATE, initial, repeat
        inputs, _, d = word.partition("/")
        return repeat((), GATE, initial(inputs, "0"*(int(d or 64)-9)+str(state)))
    if mode == "equity":
        from research.watch_head.equity.watch_head_equity import seed
        u, v = map(int, word.split("/"))
        return seed(u, v, ("00" if state else "01",))
    if mode in {"sweepread", "tritloop"}:
        from research.compass.chime.compass_chime import encode
        from research.compass.gray.compass_gray import Words, state as from_rank
        from research.compass.trit.compass_trit import pair
        data = Words(*map(int, word.split("/")))
        if mode == "tritloop":
            data = from_rank(pair(0, 0)[data.x//2])
        source = encode(data)
        return Row(orbits.cone(source, -512, 2), -512)
    if mode == "renew":
        from research.watch_head.renew.watch_head_renew import Input, seed
        u, v = map(int, word.split("/"))
        return seed(Input((u-1)//128, (v-2)//128, state))
    if mode == "balances":
        from research.watch_head.cascade.watch_head_cascade import Input, seed
        a, b, upper, lower = map(int, word.split("/"))
        u, x = divmod(upper-1, 4)
        return seed(Input((a-1)//2-u, b-a+1, u, (lower-1)//4, x, 1))
    if mode == "listen":
        from research.general.ray_listen.ray_listen import Readout
        return Readout("1", len(word)).install(word, "0"+str(state))
    if mode == "gray":
        from research.compass.gray.compass_gray import Words, Board
        board = Board(0)
        return board.encode(board.cap(), Words(*map(int, word.split("/"))).index())
    if mode == "deck":
        from research.quick_library.pulse_deck.quick_library_pulse_deck import row, load, plan, START_MEMORY
        return row(plan(*word.split("/")), load(state, START_MEMORY))
    if mode == "twowrites":
        from research.watch_head.choice.watch_head_choice import State
        return State(*map(int, word)).row()
    if mode == "routed":
        from research.watch_head.route.watch_head_route import Pair
        (a, b), (y, z) = (map(int, s) for s in word.split("/"))
        return Pair(a, b, y, 1, z, 1, 0).row()
    if mode in {"glider", "seam"}:
        from research.quad.glider.quad_glider import initial as train
        from research.quad.transfer.quad_transfer import initial as pairs
        command, bits = word.split("/")
        return (train if mode == "glider" else pairs)(bits, *map(int, command))
    if mode == "duplex":
        from research.compass.duplex.compass_duplex import install
        return install(state, 0, int(word))
    if mode == "fourkey":
        from research.compass.four import compass_four
        return Row(compass_four.state(int(word, 16), state))
    if mode == "carryscan":
        return Row("1")
    if mode == "walltest":
        from research.compass.four_alarm import compass_four_alarm
        return compass_four_alarm.install(1, int(word))
    if mode == "writeback":
        from research.motor.loop import motor_loop
        from research.quick_library.steer_word import quick_library_steer_word as motor
        return motor.seed(motor_loop.load(motor_loop.arguments(*map(int, word))))
    if mode == "rayread":
        from research.watch.ray import watch_ray
        pair = tuple(map(int, word.split("/")))
        r = watch_ray.reader(*pair)
        k = pair[state]
        start = -r.deadline(k)-60-600
        west = r.rail(k, r.origin(k)+1-start)
        return Row("".join(map(str, west[::-1]))+f"{r.initial:b}"[::-1], start)
    if mode == "shuttle":
        from research.quad.shuttle import quad_shuttle as q
        left = shuttle_wall()
        return Row(left+f"{q.word(*map(int,word)):b}"[::-1], 1-len(left))
    if mode == "ribbon":
        from research.compass.ribbon import compass_ribbon as r
        from research.compass.overview.compass import stock
        raw, mem, sign = (word.split("/")+["","0"])[:3]
        mode = "bare" if not mem else ("negative" if sign=="1" else "positive")
        _, d, n = r.layout(mode, 0)
        assert n == len(mem)
        def bed(j):
            return stock(j-94)
        body = [bed(j) for j in range(d+1)]
        body[0], body[1], body[d] = map(int, raw)
        mask = {"bare": 0, "positive": 38625, "negative": 75489}[mode]
        for i in range(18):
            body[d-18+i] ^= (mask >> i) & 1
        return Row(mem+"".join(map(str, body)), -n,
                   "".join(str(bed(-n-1-i)) for i in range(101)),
                   "".join(str(bed(d+1+i)) for i in range(101)))
    if mode in {"mxprogram","mxloop","mxalarm"}:
        from research.quick.mixer import quick_mixer as mixer
        if mode == "mxprogram":
            ops, bits = word.split("/")
            names = {op[0].upper():op for op in mixer.PAIRS}
            end = 30+54*len(ops)+256
            west = mixer.left_finite([names[c] for c in ops], end+601)
        else:
            bits = word
            end = 4098 if mode=="mxalarm" else 30+108*6
            west = mixer.left_cycle(["sample","emit"], end+601)
        if mode == "mxalarm":
            from research.quick.arrival.quick_arrival import SITES
            source = (Path(__file__).resolve().parents[1]/"Rule30"/"QuickMixerDelay.lean").read_text()
            raw = int(source.split("def base := ")[1].splitlines()[0],0)
            if int(word)<29:
                raw ^= 1 << (SITES[int(word)]-1)
        else:
            raw = mixer.row([], *map(int,bits), 1)
        return Row("".join(map(str, west[::-1]))+f"{raw:b}"[::-1], 1-len(west))
    if mode in ("quadops", "quadlag", "quadrecall", "quadpair", "cascade"):
        from research.quad.command import quad_command as q
        from research.quad.command_recall import quad_command_recall as recall
        from research.quad.command_pair import quad_command_pair as pair
        from research.quad.command_relay import quad_command_relay as chain
        prior = 1
        if mode == "quadops":
            code, n = word.split("/")
            ops = tuple(tuple(q.COMMANDS)[int(i)] for i in code)
            prior, count, number = state, 2*len(code), int(n)
        elif mode == "quadlag":
            ops, count, number = ("imply",), 90, 19
        elif mode == "quadrecall":
            ops, count, number = recall.SCRIPT, 15, recall.BASE+int(word)
        else:
            ops = pair.SCRIPT if mode == "quadpair" else chain.SCRIPT
            count, number = len(ops), pair.BASE+int(word[::-1],2)
        west = quad_left(ops, count)
        return Row(west+f"{(number<<6)|((1-prior)<<5):b}"[::-1], 1-len(west))
    if mode in ("vault", "speednand"):
        from research.watch.relay import watch_relay
        from research.watch.relay_cycle import watch_relay_cycle
        from research.watch.vault import watch_vault
        ops = tuple(tuple(map(int, s)) for s in word.split("/"))
        cycles = 6//len(ops)
        if mode == "vault":
            w = 601+cycles*sum(len(h)+len(p) for h,p in watch_vault.program(ops))
            west = watch_vault.cyclic_rail(ops, w)
            raw = watch_vault.data(state)
        else:
            w = 601+cycles*sum(51*d+35 for d,_ in ops)
            west = watch_relay_cycle.rail(ops, w)
            raw = watch_relay.data(state, 0)[1]
        return Row("".join(map(str,west[::-1]))+f"{raw:b}"[::-1], 1-w)
    if mode in ("cues", "sampler"):
        from research.quick.lifetime_input import quick_lifetime_automatic as cue
        from research.quick.sample import quick_sample as sample
        if mode == "cues":
            a,b = map(int, word)
            w, west = 740, cue.rail(740)
            raw = 0x7846|((1-a)<<8)|((1-b)<<9)|(1<<16)
        else:
            a,b,c = map(int, word)
            w, west = 1063, sample.rail(1063)
            raw = 0xf3b42f1a8|(a<<6)|(b<<11)|(c<<30)|(1<<113)
        return Row(f"{west:0{w}b}"[::-1]+f"{raw:b}"[::-1], 1-w)
    if mode in ("lasting","journey"):
        from research.compass.overview.compass import stock
        from research.compass.trip.compass_trip import seed as prepare
        if mode == "lasting":
            return Row(str(stock(186))+str(stock(187))+str(state), 200,
                       "".join(str(stock(199-i)) for i in range(101)),
                       "".join(str(stock(189+i)) for i in range(101)))
        slots = tuple((int(s[0]),s[1]) for s in word.split("/"))
        w,v = prepare(slots, state)
        return Row(f"{v:0{w+2}b}"[::-1], 149-w,
                   "".join(str(stock(148-w-j)) for j in range(101)))
    if mode in ("dfa", "duetgates", "duetloop", "duetwatch"):
        from research.general.duet_clock import duet_clock as sync
        from research.watch.duet import watch_duet as wd
        if mode == "dfa":
            letters = word.split("/")
            args = [] if len(letters)==1 else [letters[0],letters[1],int(letters[2],16)]
            return sync.seed(sync.recognize(letters[-1], *args), state)
        maps = [sync.transition(w) for w in word.split("/")]
        if mode == "duetgates":
            return sync.seed(maps, state)
        script = "".join(wd.SCRIPTS[f] or "TTTT" for f in maps)
        if mode == "duetloop":
            dx, dt = wd.measures(script)
            n = max(2,min(6,13500//dt))
            left = 150+n*(dt+dx)+600
            tape = wd.inverse("I", wd.cyclic_rail(script, left+61))
        else:
            layout = wd.Layout.make(script,"")
            left = layout.deadline+60+600
            tape = wd.rail(script,"",left+layout.origin+1)
        return Row("".join(map(str,tape[::-1]))+f"{wd.data(state, packed=mode=='duetwatch'):b}"[::-1], -left)
    if mode in ("write", "writegate", "gatepair"):
        from research.general.scanner_chain import scanner_chain as sc
        from research.compass.write.compass_write import TABLE
        def table(code):
            g = int(code, 16)
            return (g&9) + ((g&2)<<1) + ((g&4)>>1)
        if mode == "write":
            w, p = word.split("/")
            return sc.seed(int(w), p)
        if mode == "writegate":
            return sc.seed(TABLE[table(word)], f"{state:02b}SI")
        m = sc.layout(*map(table, word))
        return sc.seed(m.word, m.program(*map(int, f"{state:03b}"))+"SI")
    if mode in ("scanner", "scanraw"):
        from research.general.scanner_search import scanner_search as sc
        if mode == "scanner":
            n = len(word)
            size = 1 << (12-n)
            i = size * int(word, 2)
            w = min(sc.read_table()[i:i+size])
        else:
            w, n = map(int, word.split("/"))
        return sc.seed(w, n)
    if mode in ("fourpass", "twopass"):
        from research.general.four import four
        from research.general.twice import twice
        engine = four if mode == "fourpass" else twice
        raw, origin = engine.encode(word)
        return Row(f"{raw:b}"[::-1], -origin, f"{engine.PACKET:0{engine.WIDTH}b}")
    if mode in ("rate", "rhythm", "stagger"):
        from research.watch.fifteen import watch_fifteen as f
        from research.watch.stagger import watch_stagger as h
        from research.watch.program.watch_program import plan
        from research.watch.store.watch_store import left_cone
        ds, *tail = word.split("/")
        d, ops = int(ds), "".join(tail)
        if mode == "stagger":
            x, cmds = h.pack(d+8, h.load(*map(int, f"{state:03b}"))), h.commands(d, ops)
        else:
            x = f.pack(d, f.operand(*divmod(state, 2)))
            if mode == "rhythm":
                return Row("0"+f"{x:b}"[::-1], 0, f.WALL[::-1])
            cmds = f.commands(d, ops)
        n = len(plan(cmds))+600
        return Row("".join(map(str, reversed(left_cone(cmds, n))))+f"{x:b}"[::-1], 1-n)

    if mode in ("junction", "eqcounter"):
        from research.general.junction import junction as j
        from research.compass.overview.compass import stock
        a, b, *ops = word.split("/")
        k, n = int(a), int(b)
        width, x = j.prepare(k, n, ops[0] if ops else None)
        size = width+606*n+31
        data = f"{x % (1 << size):0{size}b}"[::-1]
        left = "".join(str(stock(-1-width-i-(93 if ops else 0))) for i in range(101))
        right = "".join(str(stock(606*n+31+i)) for i in range(101))
        return Row(data, -width, left, right)
    if mode == "port":
        from research.compass.feedback import compass_feedback as f
        from research.compass.overview.compass import stock
        c, ops = word.split("/")
        count = int(c)
        width, x = f.seed(state, (count-3)//9, count, ops)
        left = "".join(str(stock(43-width-i)) for i in range(101))
        return Row(f"{x:b}"[::-1], -width, left)

    if mode == "compass":
        from research.compass.overview import compass
        c, commands = word.split("/")
        n, x = compass.prepare(commands, int(c))
        left = "".join(str(compass.stock(-1-n-i)) for i in range(101))
        return Row(f"{x:b}"[::-1], -n, left)
    if mode == "borrow":
        from research.general.diamond import diamond
        x, n = diamond.encode(diamond.parse(word), state)
        return Row(f"{x:b}"[::-1], -n)
    if mode == "addressed":
        from research.general.traveling_dispatch import front_dispatch
        n, x = front_dispatch.prepare(tuple(map(int, word)), state)
        return Row(f"{x:0{n+763}b}"[::-1], -n)
    if mode == "distance":
        from research.watch.far import watch_far as f
        n, x = word.split("/")
        return Row("0"+f"{f.pack(int(n), int(x, 16)):b}"[::-1], 0, f.WALL[::-1])
    if mode in ("far", "quarter"):
        from research.watch.far import watch_far as f
        from research.watch.quarter import watch_quarter as q
        from research.watch.program.watch_program import plan
        from research.watch.store.watch_store import left_cone
        ds, rs, gs, *ops = word.split("/")
        d, r, g = int(ds), int(rs), int(gs, 16)
        a, b = divmod(state, 2)
        if mode == "quarter":
            x, cmds = f.pack(d+4, q.load(a, b)), q.commands(g, r, "".join(ops))
        else:
            x, cmds = f.pack(d+2, f.load(g, a, b)), f.commands(r, "".join(ops))
        n = len(plan(cmds))+600
        return Row("".join(map(str, reversed(left_cone(cmds, n))))+f"{x:b}"[::-1], 1-n)
    if mode == "marked":
        from research.quick.echo import quick_echo as q
        g, h, side = word.split("/")
        x = q.word(int(side == "B"), int(g, 16), int(h, 16), *divmod(state, 2), 0)
        return Row("01111101"+f"{x:025b}"[::-1], -7, "1011111")
    if mode in ("outpost", "returnline", "remotegate"):
        from research.quick.remote import quick_remote as q
        if mode == "outpost":
            v, u, w = map(int, f"{state:03b}")
            x = q.initial(v) | 1 << 164 | u << 171 | w << 172
        elif mode == "returnline":
            x = q.initial(state)
        else:
            x = q.initial(state >> 1) | ((state & 1) << 155) | (1874*(word == "NOT") << 112)
        return Row("01111101"+f"{x:b}"[::-1], -7, "1011111")
    if mode == "counted":
        from research.general.counted import counted
        n, g, accept, *extra = word.split("/")
        ops = tuple(counted.NAMES["ABM".index(c)] for c in "".join(extra))
        r = counted.prepare(int(n), state >> 2, int(g, 16), *divmod(state & 3, 2),
                            ops, (int(accept),))
        # Extend the cone by the same 544 cells as the browser viewport.
        width = 1-(r.stop-21)-r.first
        margin = width+544
        x = counted.controller(r.stop-21, margin) | (r.cells >> width) << margin
        return Row(f"{x:b}"[::-1], r.first-544)
    if mode in ("remote", "quad", "radial"):
        from research.quad.remote import quad_remote as f
        from research.general.radial_mux import radial_mux as r
        if mode == "radial":
            data = r.word(*map(int, f"{state:04b}"))
            left, n = radial_wall()
        else:
            left, n = station_wall()
            data = f.input_word(*divmod(state, 2)) if mode == "remote" else 4521 | (132 << 13)
        return Row(f"{left:0{n}b}"[::-1]+f"{data:b}"[::-1], 1-n)
    if mode == "pace":
        from research.quick.dispatch import quick_dispatch as q
        g, h = (int(i, 16) for i in word.split("/"))
        x = q.word(q.table(g, h), *divmod(state, 2))
        return Row("01111101"+f"{x:020b}"[::-1], -7, "1011111")
    if mode == "timed":
        from research.quick.priority import timed
        pos, x = timed.compile_row(int(word), list(map(int, f"{state:03b}")), 0)
        return Row(f"{x:0{169-pos}b}"[::-1], pos, "01", "0100110")
    if mode == "transit":
        from research.general.transitivity.transit import cycle
        c = cycle(11, 1)
        return Row("".join(str(c[i % len(c)] & 1) for i in range(3685)))
    if mode == "contact":
        from research.general.mini.mini import prepare, advance
        from research.general.mini_contact.mini_contact import put
        x, h, d = map(int, word)
        w, n = prepare((), 660)
        w = advance(w, 9)
        for i, v in ((16, x), (25696, 1-h), (25736, d)):
            w = put(w, n-i, v)
        return Row(f"{w:0{n+3}b}"[::-1], -n)
    if mode == "switch":
        from research.general.switch_chain import switch_chain as s
        records = [s.parse(w) for w in word.split("/")]
        x, n = s.prepare(records, len(records)+26, state)
        return Row(f"{x:0{n+1}b}"[::-1], -n)
    if mode == "dyadic":
        from research.general.switch_chain.switch_chain import PATCH, TILE
        return Row(f"{PATCH:0155b}"[::-1]+"1", -155, f"{TILE:076b}")
    if mode == "ripple":
        from research.general.dyadic_chain.dyadic_chain import seed
        from research.general.switch_chain.switch_chain import advance
        z = advance(seed(21), 12)
        for i, bit in zip((3, 1, 0), f"{state:03b}", strict=True):
            z = z & ~(1 << i) | (int(bit) << i)
        return Row(f"{z:022b}"[::-1], -21)
    if mode in ("unary", "policy", "handoff", "counterflip"):
        from research.watch.unary import watch_unary as wu
        from research.watch.store import watch_store as ws
        if mode == "unary":
            x = wu.pack(int(word), wu.SAMPLE)
        else:
            g = int(word[0], 16)
            h = g if mode == "counterflip" else int(word[2], 16)
            d = int(word[4:]) if mode == "policy" else 1
            x = wu.pack(d, wu.load(g, h, *divmod(state, 2)))
        if mode in ("unary", "policy"):
            return Row(f"{x:b}"[::-1], 1, wu.WALL[0]+wu.WALL[:0:-1])
        commands = wu.commands(5, "-" if mode == "counterflip" else "1?")
        n = len(wu.plan(commands))+600
        return Row("".join(map(str, reversed(ws.left_cone(commands, n))))+f"{x:b}"[::-1], 1-n)
    if mode in ("dualread", "third", "drive", "bankroute", "bankpoll", "bankflip"):
        from research.watch.dual import watch_dual as wd
        from research.watch.banks import watch_banks as wb
        from research.watch.store import watch_store as ws
        a, b = divmod(state, 2)
        x = 0
        if mode == "drive":
            commands = wd.setup(a, b)+wd.DRIVE+wd.FINAL
        elif mode == "third":
            commands = wd.program(int(word, 16), state>>2, a&1, b)
        elif mode == "dualread":
            commands = wd.program(int(word, 16), a, b)
        elif mode == "bankroute":
            commands = wb.commands(a, b, int(word), "1?", computed=True)
        else:
            x = wb.seed(a, b)
            commands = (wb.commands(a, b, 4, gate=int(word, 16)) if mode == "bankpoll"
                        else wb.commands(a, b, int(word), "-"))
        n = len(wd.plan(commands))+600
        return Row("".join(map(str, reversed(ws.left_cone(commands, n))))+"0"+f"{x:b}"[::-1], 1-n)
    if mode == "compose":
        from research.quick.composition.quick_composition import Job
        g, h, use = word.split("/")
        return Job(int(g, 16), int(h, 16), use == "A", *divmod(state, 2)).seed()
    if mode == "outputs":
        from research.quick.study_return.quick_return import seed
        return seed(*(int(k, 16) for k in word.split("/")), *divmod(state, 2))
    if mode in ("travelpair", "frontnor"):
        from research.general.traveling_pair import front_pair
        from research.general.traveling_nor import front_nor
        module = front_pair if mode == "travelpair" else front_nor
        width, value = module.prepare(word, *divmod(state, 2))
        n = width + (763 if mode == "travelpair" else 0)
        return Row(f"{value:0{n}b}"[::-1], -width)
    if mode in ("recall", "storecmd", "select", "reload", "tasks"):
        from research.watch.program import watch_program as wp
        from research.watch.store import watch_store as ws
        from research.watch.load import watch_load as wl
        x = ws.INITIAL
        gate = mode in ("recall", "select")
        if mode == "recall":
            commands = ws.recall(int(word, 16), *divmod(state, 2))
        elif mode == "storecmd":
            commands = ws.assemble(word)
        elif mode == "select":
            commands, x = wp.select(int(word, 16), *divmod(state, 2))
        elif mode == "reload":
            commands = wl.stream([(int(word, 16), state >> 2, state >> 1 & 1), str(state & 1)])
        else:
            commands = wl.stream([k if len(k) == 1 else (int(k[0], 16), int(k[1]), int(k[2]))
                                  for k in word.split("/")])
        n = len(wp.plan(commands)) + (600 if mode in ("reload", "tasks") else 1400)
        left = "".join(map(str, reversed(ws.left_cone(commands, n))))
        return Row(left + "0" + f"{x:b}"[::-1], 1-n)
    if mode in ("quick", "gate8", "chain8"):
        from research.quick.clock import quick_clock as qc
        from research.quick.activity import quick_activity as qa
        if mode == "quick":
            return qa.seed(int(word, 16))
        if mode == "chain8":
            words, _, _ = qc.chain(*map(int, word), 0, 4)
        else:
            words, _, _ = qc.gate(int(word, 16), *map(int, f"{state:03b}"), 0, 9)
        return qa.seed(words[0])
    if mode == "beacon":
        from research.quick.choice import quick_choice
        x = quick_choice.program(int(word, 16), *divmod(state, 2), 0)
        return Row("0" + f"{x:b}"[::-1], 0, "1100100")
    if mode == "front":
        from research.general.traveling_nand import front
        w, _ = front.seed(19*3, "imp" if state else "nand", *map(int, word))
        return Row(f"{w >> 37:020b}"[::-1], -20, "1010010000111010100")
    if mode == "twin":
        from research.general.twin_nand import recurrent_twin
        return recurrent_twin.seed(word.split("/"), *divmod(state, 2))
    if mode == "live":
        from research.general.live_feedback import live_feedback as lf
        code = "".join(lf.PROGRAMS[lf.parse(k)] for k in word.split("/"))
        return lf.window(divmod(state, 2), code)
    if mode in ("supply", "mini", "target"):
        from research.general.packet_target import packet_target as pt
        from research.general.packet_supply import packet_supply as ps
        from research.general.mini import mini
        records = [] if word == "-" else pt.program(word)
        m = len(records)
        if mode == "mini":
            w, j = mini.prepare(records, m+5+16, state)
        elif mode == "supply":
            w, j = ps.prepare(records, 2*m+3, state)
        else:
            diagonal = pt.encode(records, state)
            return Row(f"{pt.realize(diagonal):0{2*len(diagonal)}b}"[::-1], 1-2*len(diagonal))
        return Row(f"{w:0{j+3}b}"[::-1], -j)

    if mode == "store":
        text, address = word.split("/")
        m = len(text)
        start = nand_store.encode(text, state)
        return Row(nand_store.sites(start, m), -6*m)
    if mode == "reread":
        return ruler.SEED
    if mode == "bank":
        return recurrent_bank.seed(*map(int, word), 24)
    if mode == "actions":
        return Row(f"{actions.row(state):030b}"[::-1])
    if mode == "seven":
        return seven.seed(seven.conjunction(), tuple(map(int, word)))
    if mode == "signed":
        patch = phase_memory.full_phase(int(word))
        return Row(patch+phase_memory.RUN, -len(patch), B[::-1], B)
    from research.collision.overview.collision import B as block
    if mode == "banks":
        from research.two.banks import two_banks as banks
        code = banks.DIRECT if word == "50" else banks.COMPACT
        return Row(banks.State(*map(int, f"{state:06b}")).word(code))
    if mode == "address":
        from research.general.selective.selective import State
        return Row(State(*map(int, f"{state:06b}")).line(int(word, 16)))
    if mode == "sequence":
        from research.general.sequencer.sequencer import encode
        return Row(encode(tuple(map(int, f"{state:04b}")), int(word))[1:])
    if mode == "coupled":
        from research.general.coupled import coupled
        return Row(coupled.state(int(word, 16), state // 4, state % 4))
    if mode == "send":
        from research.general.routed_writes.routed_writes import seed
        return seed(*map(int, word), 24)
    if mode == "tape":
        from research.general.routed_tape.routed_tape import window
        pairs = [tuple(map(int, p)) for p in word.split("/")]
        return window(state//2, state%2, pairs, extra=800)
    if mode == "flow":
        from research.general.recurrent import recurrent_flow
        return recurrent_flow.load(*map(int, word))
    if mode == "scale":
        return ruler.SEED
    if mode == "archive":
        from research.general.counter.fanout import code
        return code(1).encode(word)
    if mode in ("nor", "relay", "choice"):
        return Row("1")
    if mode == "alarm":
        from research.general.trit_latch import trit_latch as latch
        m = latch.TRIT
        commands = tuple({"A": "swap01", "B": "swap12", "M": "merge"}[c] for c in word)
        program = commands + m.programs()[(0, 1, 0)]
        material = "".join(m.packet(c) for c in reversed(program)) + m.states[state]
        t = 216*len(program)
        return Row(latch.left(t, 1024)[::-1] + material, 1-t-1024)
    if mode in ("match", "collision", "dot"):
        from research.collision.chain import collision_chain
        from research.collision.memory import collision_memory
        from research.collision.dot import collision_dot
        *d, x, y = word.split("/")
        pairs = list(zip(map(int, x), map(int, y)))
        n = len(pairs)
        if mode == "dot":
            raw, center, horizon = collision_dot.initial(list(map(int, d[0])), pairs)
            return Row(f"{raw:0{2*horizon+400}b}"[::-1], -center)
        if mode == "match":
            raw, center = collision_memory.initial(list(map(int, d[0])), pairs, 400)
            left = 1248*n
            right = 156*(5*n+1)
        else:
            raw, center = collision_chain.initial(pairs, 400)
            left, right = 0, 156*n
        width = left+right
        middle = raw >> (center-left) & ((1 << width)-1)
        return Row(f"{middle:0{width}b}"[::-1], -left, block[::-1], block)
    if mode in ("grow", "edge"):
        from research.general.growing_word import diagonal
        return diagonal.seed(word) if mode == "grow" else diagonal.gate(int(word, 16), state//2, state%2)
    if mode in ("sweeps", "dispatch"):
        from research.general.nand_sweeps import nand_sweeps
        from research.general.nand_pair.nand_pair import PACKETS
        program = nand_sweeps.encode(*word.split("/")) if mode == "sweeps" else word.split("/")
        patch = "".join(PACKETS[int(op, 2)] for op in reversed(program))
        return Row(patch+f"{1 if mode=='sweeps' else state}001", -len(patch), PACKETS[2][::-1])
    if mode == "fuse":
        from research.general.nand_fuse import nand_fuse
        code = "".join(nand_fuse._packet("triples", item) for item in reversed(word.split("/")))
        return Row(code+"1001", -len(code), nand_fuse._packet("triples", "000")[::-1])
    if mode == "twice":
        from research.general.rewritten_tape import rewritten_tape
        return rewritten_tape.window(state, [tuple(map(int, x)) for x in word.split("/")], extra=800)
    if mode == "wave":
        from research.general.wave_tape import wave_tape
        return wave_tape.window((1, 1), [(state, 1), tuple(map(int, word))], extra=800)
    if mode in ("dual", "append"):
        from research.general.append import recurrent_append
        from research.general.dual_tape.recurrent_dual import seed
        if mode == "append":
            return seed(recurrent_append.encode(word), 1, 1)
        return seed(word.split("/"), state//2, state%2)
    if mode == "rotor":
        from research.general.rotating_loop.rotating_loop import DRIVER
        return Row(word[::-1]+"111", -4, "0", f"{DRIVER:019b}"[::-1])
    if mode == "retain":
        return Row(word[::-1]+f"{0xb299a0:024b}"[::-1], -4)
    if mode == "tables":
        from research.collision.bank import collision_bank
        flags, src, table, memory = [list(map(int, a)) for a in word.split("/")]
        board = collision_bank.initial(flags, src, [collision_bank.Record(*table)], memory)
        return Row(board.patch, board.start, block[::-1], block)
    if mode == "trip":
        from research.general.round_trip import round_trip
        n = int(word)
        k, m = 6*n+10, 180*n+379
        j, end = 6*m+8-k, 1860*n+3910+51
        width = j + end + 601
        x = round_trip.controller(width, k, m) % (1 << width)
        return Row(f"{x:0{width}b}"+f"{4521+4*state:013b}"[::-1], -end-600)
    if mode == "marker":
        from research.general.right_memory import right_memory
        return Row("1"+f"{4521+4*(1-int(word)):013b}"[::-1], 0,
                   "".join(map(str, right_memory.clock())))
    if mode == "capture":
        from research.general.capture.capture import Query, Station, source_at
        q = Query(tuple(map(int, word)), state, 3)
        station = Station(q.cutoff)
        start = -station.first-620
        x = station.assemble(source_at(q.start), start)
        return Row(f"{x:0{station.origin-start+5}b}"[::-1], start)
    if mode == "balance":
        from research.general.weighted.weighted import product
        from research.general.polynomial_latch.polynomial_latch import assemble
        x, _, end, _ = assemble(product(word, word), 40)
        return Row(f"{x:0{2*end+8}b}"[::-1], -end-6)
    if mode in ("watch", "watchgate"):
        from research.general.watched import watched
        v = int(word, 16)
        n = 4*len(word)
        if mode == "watchgate":
            n, v = 52, watched.gate(v, state//2, state%2)
        return Row("00"+watched.cells(v, n), 0, watched.WALL[::-1])
    if mode in ("sensor", "schedule", "adder"):
        from research.general.sensor_synth import sensor_synth as ss
        if mode == "schedule":
            word = f"{ss.compile_byte(int(word[::-1], 2)):013b}"[::-1]
        elif mode == "adder":
            word = f"{ss.half_adder(*map(int, word))[0]:05692b}"[::-1]
        from research.general.sensor_orbit.sensor_orbit import SensorCompiler
        c = SensorCompiler(373*(20 if state else 72)+600)
        return Row(f"{c.left(state):0{c.width}b}" + "1010" + word, 1-c.width)
    if mode == "fork":
        controller = branch_prefix()
        input_bits = f"{5128+16*int(word, 2):013b}"[::-1]
        return Row(controller+input_bits, 11-len(controller))
    if mode == "fresh":
        from research.general.fresh_storage import fresh
        return Row("0", 0, f"{fresh.DRIVE:019b}")
    if mode == "couple":
        from research.general.coupled_read import recurrent_couple
        return recurrent_couple.seed(f"{state:02b}", word.split("/"))
    if mode == "echo":
        from research.general.echo_path import echo_path
        return echo_path.window(divmod(state, 2), list(map(echo_path.table, word.split("/"))))
    if mode == "boundary":
        from research.general.packet_diagonal.packet_diagonal import seed
        first, *cycle = map(int, word)
        body = f"{seed(state, [first]):0460b}"[::-1]
        length = 456*len(word)
        tail = seed(0, cycle+[first]) % (1 << length)
        return Row(body, -460, f"{tail:0{length}b}")
    raise ValueError(mode)


for trace in json.load(sys.stdin):
    mode, word, state = (trace[k] for k in ("mode", "word", "state"))
    seed = expected(mode, word, state)
    if mode == "dot":
        source = Row(**trace["seed"])
        assert orbits.cone(source, seed.start, seed.start+len(seed.data)) == seed.data
    else:
        assert seed == Row(**trace["seed"]), (mode, word, state, "seed")
    windows = [(t, x, len(s)) for t, x, s in trace["samples"]]
    if mode == "bell":
        from research.compass.ring.compass_ring import verify
        verify(seed, {(t, x-t, len(s)): s for t, x, s in trace["samples"]}, 512)
        continue
    edit = tuple(trace["edit"]) if trace["flip"] else None
    changes = []
    if mode == "flaglink" and "/" in word:
        from research.forward_loom_braid.bell110_link.forward_loom_braid_bell110_link import FLIPS
        changes = [FLIPS[list(FLIPS)["XYZWAP".index(word[-1])]]]
    if mode == "dyad" and "/" in word:
        from research.watch_head_canal.dyad.watch_head_canal_dyad import edits
        changes = list(edits(*map(int, word[:2]), int(word[-1]=="A"), int(word[-1]=="B")))
    if mode == "drain" and "/" in word:
        from research.compass_queue.flare_resend_drain.compass_queue_flare_resend_drain import PROBES
        t, x = PROBES[list(PROBES)["WPRE".index(word[-1])]]
        changes = [(t, seed.start+x)]
    if mode == "miss2" and word == "1/X":
        changes = [(98, 120)]
    if mode == "repeater" and word == "E/101/X":
        changes = [(0, 5)]
    if mode == "ring110" and "/" in word:
        changes = [(11, 7)]
    if mode == "bell110" and "/" in word:
        changes = [(17, -1) if word.endswith("/1") else (56, -19)]
    if mode == "strip110" and "/" in word:
        changes = [(12, int(word.endswith("/B")))]
    if mode == "atlas110" and word.endswith("/X"):
        changes = [(11, -1)]
    if mode == "twice110" and word.endswith("/X"):
        changes = [(50, -28)]
    if mode == "fourtag" and word.endswith("/X"):
        changes = [(208611, 2571)]
    if mode == "station4" and word.endswith("/X"):
        changes = [(64012, 2571)]
    if mode == "taglink":
        changes = {"111/A": [(2,539)], "111/B": [(2,543)], "111/D": [(1685,2)]}.get(word, [])
    if mode == "rivet" and word == "loud/X":
        changes = [(644, 3)]
    if mode == "wheel" and "/" in word:
        from research.forward_loom.wheel_run.forward_loom_wheel_run import ADMIT, PERIOD, PIN
        changes = [(ADMIT+PERIOD*(int(word[-1])-1), PIN)]
    if mode in ("meter", "thirteen"):
        from research.watch_head_canal.meter_vote.watch_head_canal_meter_vote import edge
        bits, _, action = word.partition("/")
        fast = mode == "thirteen"
        if action == "N":
            send = bits.count("1") >= 2
            changes = [(t, edge(t, send)+d) for t in range(125 if send else 151) for d in (1, 2, 4)]
        elif action == "C":
            changes = [(52 if len(bits) == 3 else 4654, 5)]
        elif action.startswith(("P", "S")):
            t = (13 if fast else 26)*int(action[1:])
            changes = [(t+(7 if fast else 19), -2)] if action[0] == "P" else [(t, 1 if fast else 5)]
    if mode == "recall85" and word.endswith("/X"):
        changes = [(1468, 85)]
    if mode == "scanmeter" and "/" in word:
        changes = [(14510, 141153)] if word.endswith("/X") else [(458588, 5)]
    if mode in ("cadence", "plane") and word.endswith("/X"):
        changes = [(30, 30)]
    if mode == "vote" and word.count("/") == 2:
        from research.hidden_tile.holly_vote.hidden_tile_holly_vote import PERIOD, ADMIT, PIN
        changes = [(PERIOD*j+ADMIT, PIN) for j, c in enumerate(word.split("/")[2]) if c == "1"]
    if mode == "exchange":
        from research.quick_stop.tripwire.quick_stop_tripwire import DATA
        changes = [(154, x) for x, a, b in zip(DATA, word[:3], "100", strict=True) if a != b]
        if "/" in word and int(word[-1]) != int(word[1:3] == "00"):
            changes.extend((770, x) for x in (29, 30, 31))
    if mode == "tripwire":
        from research.quick_stop.tripwire.quick_stop_tripwire import DATA
        changes = [(154, x) for x, a, b in zip(DATA, word[:3], "100", strict=True) if a != b]
        if "/" in word and int(word[-1]) != int(word[:3] == "100"):
            changes.append((704, 63))
    if mode == "triplet" and "/" in word:
        changes = [(11, int(word.split("/")[1]))]
    if mode == "loopback" and "/" in word:
        _, pin, *laps = word.split("/")
        changes = [(22*int(laps[0] if laps else 0)+(22 if pin == "23" else 11), int(pin))]
    if mode == "qflag":
        if word in ("H1", "H2"):
            changes = [(182, 212 if word == "H1" else 210)]
        elif word not in ("ZERO", "RULE"):
            changes = [(170, x) for x, a, b in zip((201, 200, 198, 195), "0110", word, strict=True)
                       if a != b]
    if mode == "qrestore":
        from research.watch_head_canal.runway.watch_head_canal_runway_double import TRIALS
        from research.watch_head_canal.runway_full.watch_head_canal_runway_full import Q
        tape, mask = word.split("/")
        changes = [(t, Q+t+j) for (t, j), active in zip(TRIALS[tape], mask, strict=True)
                   if active == "1"]
    _, readings = orbits.sample(seed, windows, flip=edit, flips=changes)
    for (tick, site, shown), actual in zip(trace["samples"], readings, strict=True):
        assert shown == actual, (mode, word, state, tick, site, shown, actual)
