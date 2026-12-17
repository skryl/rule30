// Ordinary Rule 30 replay for the synchronous Bell receiver.
// The heads expose only a one-cell read and relative horizontal motion.
// The controller shares one time advance across all three heads.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using U = std::uint64_t;
using I = std::int64_t;

// At each tick keep rays -106..149. The 143-cell upper tail from
// ray 7 is exact, and omitted lower rays cannot enter this frame.
class Diagram {
    static constexpr I width = 106;
    std::array<U,4> word{};
    U elapsed = 0, budget, reads = 0;
    I lowest = -2, record = 0, timer = 0;

    static U update(U x, U hi) {
        return x ^ ((x >> 1) | (hi << 63) | (x >> 2) | (hi << 62));
    }

    void step() {
        U more = word[1] >> 49;  // rays 7 and 8 after the uppermost cell
        word[0] = update(word[0], word[1]);
        word[1] = update(word[1], word[2]);
        word[2] = update(word[2], word[3]);
        word[3] = update(word[3], more);
    }

public:
    Diagram(const std::string &seed, U install, U limit) : budget(limit) {
        if (seed.size() != 150 || seed.find_first_not_of("01") != std::string::npos)
            throw std::runtime_error("need 150 seed bits");
        for (int i=0;i<150;++i)
            word[(i+width)/64] |= U(seed[i]-'0') << ((i+width)%64);
        for (U t=0;t<install;++t) step();
    }

    void advance(unsigned n) {
        if (n > budget-elapsed) throw std::runtime_error("replay budget exhausted");
        elapsed += n;
        for (unsigned i=0;i<n;++i) step();
    }

    bool bit(I ray) {
        ++reads;
        lowest = std::min(lowest,ray);
        if (ray < -width) throw std::runtime_error("moving strip too narrow");
        if (ray > 149) ray = 7+(ray-7)%143;
        return (word[(ray+width)/64] >> ((ray+width)%64)) & 1;
    }

    void peaks(I d, I t) {
        record = std::max(record,d-6);
        timer = std::max(timer,t-6);
    }

    void emit(unsigned spent, bool empty, bool bit, bool gate) const {
        std::cout << (elapsed-spent)/32 << " " << elapsed << " "
                  << (empty ? "-" : (bit ? "1" : "0")) << " " << gate << "\n";
    }

    void report() const {
        std::cout << "stats " << reads << " " << -2-lowest << " "
                  << record << " " << timer << "\n";
    }
};

class Head {
    Diagram &board;
    I pos;
public:
    Head(Diagram &b, I start) : board(b), pos(start) {}
    void left() { --pos; }
    void right() { ++pos; }
    bool bit() { return board.bit(pos); }

    // Fixed finite walk to the right and back, collapsed for replay.
    bool look(unsigned steps) {
        pos += steps;
        bool value = bit();
        pos -= steps;
        return value;
    }
    bool home() { bool here = bit(); return here != look(143); }

    // Write-only diagnostics, no coordinate returned to the controller.
    void log(const Head &other) const { board.peaks(pos,other.pos); }
};

struct Slot { unsigned phase; bool odd; };

class Receiver {
    Diagram &board;
    Head probe, depth, timer;
    bool negative = false;
    std::vector<std::string> table;
    unsigned mark;
    U top, cap = 1;
    unsigned extra = 0;

    unsigned colour() {
        constexpr unsigned displays[] = {31,23,18,4,13,27,17,12,1,16,30,0,8};
        unsigned word = 0;
        for (unsigned i=0;i<5;++i) word |= unsigned(probe.look(9+i)) << i;
        for (unsigned i=0;i<13;++i) if (word == displays[i]) return i;
        throw std::runtime_error("unknown colour");
    }

    Slot next(Slot s) const {
        return {unsigned((s.phase+1)%table.size()),!s.odd};
    }
    static unsigned sign(Slot s) { return s.odd ? 12 : 1; }
    unsigned tint(Slot end) const { return (64*cap*sign(end))%13; }
    bool vacant(Slot s, unsigned offset) { return colour() == (offset+sign(s))%13; }

    void strobe(int dir, unsigned spent=0) {
        board.advance(32-spent);
        if (dir) {
            if (timer.home()) negative = dir < 0;
            if (negative == (dir < 0)) timer.right(); else timer.left();
            if (timer.home()) negative = false;
        }
        depth.log(timer);
    }

    bool measure() {
        bool newRecord = false;
        do {
            if (depth.home()) newRecord = true; else depth.left();
            probe.left();
        } while (!probe.bit());
        do {
            probe.right();
            depth.right();
        } while (!probe.bit());
        depth.log(timer);
        return newRecord;
    }

    void reset() {
        while (!depth.home()) depth.left();
        measure();
    }

    void hop(int dir, unsigned spent=0) {
        do { strobe(dir,spent); spent=0; } while (!measure());
    }

    void pop(int dir, unsigned old, unsigned spent=0) {
        for (;;) {
            hop(dir,spent);
            unsigned now = colour(), jump = (now+13-old)%13;
            if (jump == 1 || jump == 12) return;
            old = now;
            spent = 0;
        }
    }

    Slot pass(Slot s, unsigned offset) {
        reset();
        while (!vacant(s,offset)) {
            pop(1,colour());
            s = next(s);
        }
        for (unsigned j=0;j<extra;++j) hop(1);
        return s;
    }

    void land() {
        while (!timer.home()) strobe(1);
    }

    void append(Slot s, Slot end, bool fresh, bool bit) {
        if (auto e=pass(s,tint(end)); e.phase!=end.phase || e.odd!=end.odd)
            throw std::runtime_error("end slot mismatch");
        for (int i=0;i<6;++i) hop(1);
        U a = end.phase == mark ? (bit ? 23 : 9) : (bit ? 25 : 3);
        if (end.odd) a = 26-a;
        U active = 4096*cap + 64*(63*top-a) - (fresh ? 0 : a+13);
        U phase = 0;
        do {
            strobe(phase < active ? -1 : 0);
            phase = (phase+1) % (8192*cap);
        } while (!measure());
        for (int i=0;i<4;++i) hop(0);
        land();
    }

public:
    Receiver(Diagram &world, const std::vector<std::string> &rules, unsigned target, U z)
        : board(world), probe(world,-2), depth(world,6), timer(world,6),
          table(rules), mark(target), top(13+26*z) {
        if (table.empty() || mark>=table.size() || z > (U(1)<<36))
            throw std::runtime_error("bad table or replay payload");
        for (const auto &r:table)
            if (r.find_first_not_of("01") != std::string::npos)
                throw std::runtime_error("bad appendant");
        while (cap <= top) cap *= 2;
        for (U i=top+1;i<cap;i+=i&-i) ++extra;
    }

    void replay(unsigned visits) {
        strobe(0);
        Slot head{0,false}, end = pass(head,0);
        for (int i=0;i<5;++i) hop(1);
        hop(-1);
        land();
        while (visits--) {
            reset();
            unsigned offset = tint(end), old = colour();
            bool empty = vacant(head,offset);
            unsigned wait = (26-6*(offset+sign(head))%26)%26;
            board.advance(wait);
            bool bit = probe.look(17); // ray 15
            board.advance(1);
            bool gate = probe.look(11); // ray 9
            board.emit(wait+1,empty,bit,gate);
            if (empty || !visits) return;

            pop(0,old,wait+1);
            const auto &rule = table[head.phase];
            head = next(head);
            bool fresh = vacant(head,offset);
            if (bit) for (char b:rule) {
                append(head,end,fresh,b=='1');
                end = next(end);
                fresh = false;
            }
        }
    }
};
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc < 8) throw std::runtime_error("seed install limit mark payload visits rules...");
        Diagram board(argv[1],std::stoull(argv[2]),std::stoull(argv[3]));
        Receiver machine(board,{argv+7,argv+argc},std::stoul(argv[4]),std::stoull(argv[5]));
        machine.replay(std::stoul(argv[6]));
        board.report();
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
