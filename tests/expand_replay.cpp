// Independent light cone for a stationary two-counter timing strip.
// Read an H/F/S command word on stdin, without the two final holds.
// Optionally change site -3 at a specified tick. Print every hit.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Byte = std::uint8_t;
using U = std::uint64_t;

// Given the previous two cells (a,b) and eight bits on the next row,
// solve leftward. The initial a is the low bit of the result.
std::array<unsigned,1024> table() {
    std::array<unsigned,1024> out{};
    for (unsigned key=0; key<1024; ++key) {
        unsigned state=key>>8, bits=0;
        for (int i=0; i<8; ++i) {
            bits |= (state&1)<<i;
            unsigned next = ((key>>i)&1) ^ (state!=0);
            state = 2*(state&1)+next;
        }
        out[key] = bits | (state<<8);
    }
    return out;
}

const auto undo = table();

struct West {
    std::vector<Byte> data;
    size_t length;
    explicit West(size_t n, size_t capacity) : data(capacity/8+3), length(n) {
        unsigned a=99007, b=64640;
        for (size_t j=0; j<n; ++j) {
            data[j/8] |= (a&1)<<(j%8);
            unsigned c = ((a>>1) | ((a&1)<<16)) ^ (a|b);
            b=a;
            a=c;
        }
    }

    void emit(int n, unsigned a, unsigned b) {
        while (n--) {
            unsigned last = (((a>>n)&1) + 2*((b>>n)&1))<<8;
            for (size_t j=0; j<=length/8; ++j) {
                last = undo[(last&768) | data[j]];
                data[j] = Byte(last);
            }
            ++length;
        }
    }

    void place(int n, unsigned value) {
        length += n;
        for (size_t j=0; j<(length+7)/8; ++j) {
            value |= unsigned(data[j])<<n;
            data[j]=Byte(value);
            value >>= 8;
        }
    }

    void omit() {
        if (!(data[0]&1)) throw std::logic_error("missing launch guard");
        --length;
        for (size_t j=0; j<(length+7)/8; ++j)
            data[j]=Byte((data[j]>>1) | (data[j+1]<<7));
    }

    void command(char mode) {
        emit(14,12375,8080);
        place(8,92);
        emit(6,29,0);
        for (int k=0; k<15; ++k) {
            omit();
            emit(10,509,0);
        }
        if (mode=='H') {
            place(2,2);
            emit(9,342,9);
            place(5,23);
        } else {
            place(1,1);
            emit(7,124,3);
            place(6,mode=='F' ? 41 : 33);
        }
    }
};

bool detector(const std::vector<U>& x, size_t at) {
    size_t i=at/64;
    int s=at%64;
    auto read = [&](size_t j) {
        return s ? (x[i+j]>>s) | (x[i+j+1]<<(64-s)) : x[i+j];
    };
    return read(0)==0x71b3a5485df96773ULL && read(1)==0x66f0a5eb4a8eae6aULL &&
           read(2)==0x8ad5cd4e3678b2e8ULL && (read(3)&1023)==0x32b;
}

void replay(std::string commands, size_t edit) {
    if (commands.find_first_not_of("HFS")!=std::string::npos)
        throw std::invalid_argument("expected an H/F/S word");
    commands += "HH";
    constexpr size_t extra=34;
    size_t stop=extra;
    for (char c : commands) stop += c=='H' ? 179 : 177;
    West west(201+extra,201+stop);
    for (auto it=commands.rbegin(); it!=commands.rend(); ++it) west.command(*it);
    if (west.length!=stop+201) throw std::logic_error("misaligned tape");
    std::vector<U> x((2*stop+202)/64+5);
    for (size_t i=0; i<west.length; ++i) {
        size_t j=west.length-1-i;
        x[i/64] |= U((west.data[j/8]>>(j%8))&1)<<(i%64);
    }
    for (size_t i=0; i<7; ++i) {
        size_t j=west.length+i;
        x[j/64] |= U((87>>i)&1)<<(j%64);
    }
    for (size_t t=0; t<=stop; ++t) {
        size_t at=stop-t;
        if (t==edit) x[(at+197)/64] ^= U(1)<<((at+197)%64);
        if (detector(x,at)) std::cout << t << '\n';
        if (!at) break;
        // Advance site order west to east, removing both cone edges.
        size_t words=(2*(at-1)+202+63)/64;
        for (size_t j=0; j<words; ++j) {
            U a=x[j], b=x[j+1];
            x[j] = a ^ ((a>>1) | (b<<63) | (a>>2) | (b<<62));
        }
    }
}
} // namespace

int main(int argc, char** argv) try {
    if (argc>2) throw std::invalid_argument("usage: expand_replay [edit_tick]");
    std::string word;
    std::getline(std::cin,word);
    replay(word, argc>1 ? std::stoull(argv[1]) : ~size_t{0});
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
