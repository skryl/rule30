"""All four unary Boolean functions as synchronized Rule 30 register instructions."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_phase import effective, layers, pair, tick
from research.hidden_tile.follow.hidden_tile_follow_register import install as register


PLATES = {
    "1": 0x14c826d4f5892ef950e88aa42fd1650e6b0dbc648f74fa4d04b6a29af3112ef1a4efc9f9c4c9b1781cc9fe84bc8c634130c2330fab6303b4b4d04a824190f98ab7a7588182cb75e8f023b49e784b95374d661590ee0c7655dba3023038a36932cb7d9296bbf95c9a0d69c87fcafa7423abd0d24e38866fc03d49d939ec38ba5f9c3923ed2dc171fb02fd0f123261db92e76a2e51de629321a7791886e26bb0dd640bfda7ff7147ab086548307986df982c7645fe2c87a373cbdbcde199a71552fd7935762c7e4bf81770d3a4ce08b4328e6a0f3c0cabc8593f746b0797f97fbe20d17a36e806e229fc89507619389f95def9500b7633029a1fd245649106d27eb572e693005f4eb43f254c6e6358fd1fec102cb03160421bf7c28ece4229dd47bf84ec00b591d104d9266b965b056eb7ed13634c18243a4bf4cf8e6d8407a3e1b9c6f965f86a5bd0e4cdc6027490c912ef8f4bf4c658f2f4571603be9ce18a15108384146d3830c369516d9aba01f78912f5cc21f7599ae525ecc0031879bbec5b6153a18bea23122dcdf3aec09ed6e410747250acd093d448b587584db52fdde827652b7eb39c6e808612cb7647376ecc10adef6dc32c0f8c03a92daee78e9f239de4dc9d65dd3486259cdb7cae6fcbfa656eb182bedcb6e912,
    "0": 0x14c826d4f5892ef950e88aa42fd1650e6b0dbc648f74fa4d04b6a29af3112ef1a4efc9f9c4c9b1781cc9fe84bc8c634130c2330fab6303b4b4d04a824190f98ab7f17a23dfaf9e394e992a8cd26f7fccd66069ef35e275f8e7dbb9aca83b4c86bcddd56f49ba1bce30289d12002e15486840e541c5f5d1362188b7170ba50f99f822d5311e01e0106e2b6186250eb4664b53b1f8c73bc93a91cdee6a578ed9e7bc293fe55b30e7281066d273e76e456880cf260194fa5b8f4ffba8f3c98d229025bd35762c7e4bf81770d3a4ce08b4328e6a0f3c0cabc8593f746b0797f97fbe20d17a36e806e229fc89507619389f95def9500b7633029a1fd245649106d27eb572e693005f4eb43f254c6e6358fd1fec102cb03160421bf7c28ece4229dd47bf84ec00b591d104d9266b965b056eb7ec8e83944c3c4a47c712d3fb34eb3f8adfb299299e92bc0871f1e043db822d0536bc70f811631e72f599e803ae8f16161da07e0e6f7e9b0c277e02cf87d6b563d9675d90a93584979758fac7e2f90eda90b94dc2c679142d187497e38cf8f5d1753b34f9231693d448b587584db52fdde827652b7eb39c6e808612cb7647376ecc10adef6dc32c0f8c03a92daee78e9f239de4dc9d65dd3486259cdb7cae6fcbfa656eb182bedcb6e912,
    "H": 0x14c826d4f5892ef950e88aa42fd1650e6b0dbc648f74fa4d04b6a29af3112ef1a4efd5da4a126989b7266ee625fb46ca50a330987f01f63573047a79fe914b14762f69cf5f921a77eb39768f8720a3d89cc0d97fce289f331c3f62aca83b4c86bcddd56f49ba1bce30289e1dca6c8ec7ed15758cb07b4cb8ecc9d939ec38ba5f9c3923ed2dc171fb02f70bc8d17008ad1c7ed5f6f8785e6f1213ea082cae83c61e51ee614be1e220223602cb24775a0dcc1947395276f1cc9a10cc79021fae50738050c939ebb21608122ea2e91e4c28d8c349331bded20e361b7b5b84d7b7f866b8e232aa0ed116bba8d093bca7f018575195b6c9f4a928bccb868422e4ff22b6ca71151b3454e43d10bedd4d58fd1fec10588e6ce5780000cca45861236d379e29a14d06c1f2495f31ee8ccd71f6ccb592fe069ae1a28b62b93ae1feb65f8adfb299299e92bc08858f27bd20539cd4583967cf227d3a244ec73484248cbcc21ac095fc944719b14e8bf1067f5140cf61b9909e975ae0fe786eda5eacb29f1a90b94dc2c679142d187497e38cf8f5d1753b34f9231693d448b587584db52fdde827652b7eb39c6e808612cb7647376ecc10adef6dc32c0f8c03a92daee78e9f239de4dc9d65dd3486259cdb7cae6fcbfa656eb182bedcb6e912,
    "N": 0x14c826d26c168274aea7a008959cf837abbdf3efae2b3f02f15aba285537f913dbb4a9c0f911858ceb6942fff06614049921af4e726830425ff11d1295ca4a387d91d8fda2aeb1960f69971d993b273d87174bf387247da5b82e3f605ee1791a2e0115a38fdabedf0f90baa26cd07f0186232b97ee63b2cbda756238c2f50f99f822d5311e01e0106e2b616a458146edc0fbeb1265f9bc1e8841eb03226bb0dd640bfda7ff7147ab086548307986df982c7645fe2c87a373cbdbcde199a71552fd7935762c7e4bf81770d3a4ce08b4328e6a0f3c0cabc8593f746b0797f97fb26bff2ee0bca8f6099228ee397b5787672a61f41e77a743d67bef515e47ef6bdf1860d245649106e5503e106274205d32cf2060ce190a52a689e7289f35fa99fe1e29a14d06c1f2495f053322dc3626ae23c4054a281670122b93346e4aca1ec2b99fba5714dfe20f592ddabe605b3d93a99486bfd1170bf58f92b6ea1dbbe21abf207e0e6f7e9b0c277e02cf87d6b563d9675d90a93584979758fac7e2f90eda90b94dc2c679142d187497e38cf8f5d1753b34f9231693d448b587584db52fdde827652b7eb39c6e808612cb7647376ecc10adef6dc32c0f8c03a92daee78e9f239de4dc9d65dd3486259cdb7cae6fcbfa656eb182bedcb6e912,
}


@cache
def fields(op):
    q = PLATES[op]
    result = []
    for p in range(34):
        assert effective(q) == pair(p+19)
        result.append(q)
        q = tick(q | (pair(p) << 3789)) % (1 << 3789)
    assert q == result[0]
    return result


WIDTH = 4983
TICKS = 3742
DISPLACEMENT = 1241


def position(n):
    return 1909+TICKS*n, -503-DISPLACEMENT*n


@cache
def slot(op, phase):
    if op not in PLATES:
        raise ValueError("use H, N, 0, or 1")
    p = (16+32*phase)%34
    read = layers(1)[(p+19)%34]
    return f"{read:01194b}"[::-1]+f"{fields(op)[p]:03789b}"[::-1]


@cache
def background(tail="H"):
    return "".join(slot(tail, i)[::-1] for i in range(17))


def install(a, b, c, program, *, tail="H"):
    head = register(a, b, c)
    terms = [slot(op, i%17) for i, op in enumerate(program)]
    prefix = "".join(reversed(terms))+head.left[:1194][::-1]
    offset = len(program)%17*WIDTH
    return Row(prefix+head.data, -2931-len(program)*WIDTH,
               background(tail)[offset:]+background(tail)[:offset])


def decode(row, n):
    j = -3483-WIDTH*n
    code = sum(row[j+i] << i for i in range(4))
    p = (16+32*n)%34
    matches = [k for k in PLATES if (fields(k)[p] >> 3237) & 15 == code]
    if len(matches) != 1:
        raise ValueError("unrecognized opcode")
    return matches[0]


def _packed(row, probes, changes):
    start = min(x-t for t, x in probes)
    p = int(cone(row, start, 44)[::-1], 2)
    now = 0
    for t, x in probes:
        while now < t:
            if now in changes:
                p ^= 1 << (changes[now]-start-now)
            p = tick(p)
            now += 1
        yield (p >> (x-t-start)) & 1


def replay(a, b, c, program, *, backend="auto", extra=0, flips=(), tail="H"):
    n = len(program)+extra
    if extra < 0 or len(set(flips)) != len(flips) or any(k < 0 or k > n for k in flips):
        raise ValueError("use nonnegative extra and distinct flip indices in range")
    row = install(a, b, c, program, tail=tail)
    probes = [(155, 0), (375, 0)]+[position(k) for k in range(n+1)]
    changes = [position(k) for k in flips]
    if backend == "packed" or (backend == "auto" and not EXE.is_file()):
        name, reads = "packed", list(_packed(row, probes, dict(changes)))
    else:
        name, raw = sample(row, [(t, x, 1) for t, x in probes], backend, flips=changes)
        reads = list(map(int, raw))
    return name, tuple(reads[:2]), tuple(reads[2:])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in "abc":
        parser.add_argument(key, type=int, choices=(0, 1))
    parser.add_argument("program", help="H hold, N invert, 0 clear, 1 set")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--tail", choices=tuple(PLATES), default="H")
    parser.add_argument("--flip", type=int, action="append", default=[])
    args = parser.parse_args()
    engine, start, data = replay(args.a, args.b, args.c, args.program,
                                 extra=args.extra, flips=args.flip, tail=args.tail)
    print(engine, "diagnostic" if args.flip else "ordinary orbit")
    print(f"site 0 at ticks 155 and 375 reads {start[0]} and {start[1]}")
    for n, bit in enumerate(data):
        t, x = position(n)
        tag = ("start" if n == 0 else "tail" if n > len(args.program)
               else {"H": "hold", "N": "invert", "0": "clear", "1": "set"}[args.program[n-1]])
        suffix = "  flip after reading" if n in args.flip else ""
        print(f"{tag:6s}  tick {t:7d}  site {x:7d}  bit {bit}{suffix}")
