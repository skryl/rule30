// Four forward-only cursors on one compact Rule 30 stream.
// The compact panel has no program header. The one marked rule's
// displacement (2486) is supplied here to test the cursor logic.
#include <cstdint>
#include <iostream>
#include <stdexcept>

using U = std::uint64_t;

// Rays -126 through 1 in increasing bit order, with zeros to the right.
struct Cursor {
    U west=0, east=U(3)<<62, time=0;

    void tick() {
        west ^= (west>>1) | (west>>2) | (east<<63) | (east<<62);
        east ^= (east>>1) | (east>>2);
    }

    explicit Cursor(U start) {
        for (U i=0; i<32*start+1; ++i) tick();
    }

    int gap() const {
        if (!((east>>60)&1)) throw std::runtime_error("source is low");
        U upper = east & ((U(1)<<60)-1);
        if (upper) return __builtin_clzll(upper)-3;
        if (!west) throw std::runtime_error("incomplete interval");
        return 61+__builtin_clzll(west);
    }

    void advance(unsigned n=1) {
        for (unsigned i=0; i<32*n; ++i) tick();
        time += n;
    }

    void join(const Cursor& other) {
        if (time>other.time) throw std::runtime_error("temporal rewind");
        while (time!=other.time) advance();
    }
};

struct Scouts {
    Cursor lead, saved;

    int read(Cursor& base) {
        unsigned wins=0;
        while (wins<814) {
            lead.advance();
            if (lead.gap()<=base.gap()) continue;
            if (++wins==302) saved.join(lead);
        }
        if (saved.gap()==lead.gap()) return -1;
        bool one = saved.gap()>lead.gap();
        base.join(one ? saved : lead);
        return int(one);
    }

    void chase(Cursor& base, Cursor& tail, unsigned displacement) {
        tail.join(base);
        while (read(tail)>=0) {}
        std::cout << "empty " << tail.time << " scout " << lead.time;
        for (unsigned n=0; n<=displacement/3; ++n) {
            unsigned rate = n<displacement/3 ? 3 : displacement%3;
            do {
                lead.advance();
                base.advance(rate);
            } while (lead.gap()<tail.gap());
        }
        std::cout << " final scout " << lead.time << " launch " << base.time << '\n';
        lead.join(base);
        saved.join(base);
        tail.join(base);
    }
};

void replay(bool mark) {
    Cursor data(mark ? 3493 : 2469);
    Cursor tail=data;
    Scouts scouts{data,data};
    int bit = scouts.read(data);
    std::cout << "001" << mark << " head " << bit << " survivor " << data.time << '\n';
    if (bit!=int(mark)) throw std::runtime_error("wrong head");
    if (bit) {
        scouts.chase(data,tail,2486);
        if (32*data.time!=325864288) throw std::runtime_error("bad arrival");
    } else if (32*data.time!=52064 || scouts.read(data)!=-1) {
        throw std::runtime_error("bad empty read");
    }
}

int main() {
    replay(false);
    replay(true);
}
