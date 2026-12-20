// Undo a known two-bit trace on the left of a moving Rule 30 clock.
// The basic table inverts three updates of eight sites. Each stage needs
// the previous byte at the same stage and this byte at the previous stage.
// Small calls batch independent table lookups along diagonals.
// Large SIMD calls instead process 512 single-bit stages at a time.
// The clock trace is input, never inferred from an answer.
#include "simd.hpp"
#include <array>
#include <iostream>

namespace {
using namespace simd;
using Byte = std::uint8_t;
using Bytes = std::vector<Byte>;
constexpr int lanes = 16;
constexpr int states = 64;
alignas(64) int undo[states*256];

int restore(int pair, int byte) {
    for (int i=7; i>=0; --i)
        pair = (pair<<1) | (((byte>>i)&1) ^ int((pair&3)!=0));
    return pair&255;
}

void initialize() {
    for (int key=0; key<states*256; ++key) {
        int value=key&255, next=0;
        for (int t=0; t<3; ++t) {
            value=restore((key>>(8+2*t))&3,value);
            next|=(value&3)<<(8+2*t);
        }
        undo[key]=value | next;
    }
}

void scalar(Byte *p, size_t size, const int *border, size_t count) {
    for (size_t t=0; t<count; ++t) {
        int last=border[t];
        for (size_t j=0; j<size; ++j) {
            last = undo[(last & 0x3f00) | p[j]];
            p[j]=Byte(last);
        }
    }
}

#ifdef X86_DISPATCH
__attribute__((target("avx512f"))) void avx512(
        Byte *p, size_t size, const int *border, size_t count) {
    const __m512i hi=_mm512_set1_epi32(0x3f00), lo=_mm512_set1_epi32(255);
    const __m512i order=_mm512_set_epi32(14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,15);
    for (;count>=16;count-=16,border+=16) {
        __m512i last=_mm512_setzero_si512();
        const __m512i initial=_mm512_loadu_si512(border);
        for (size_t j=0;j<size+15;++j) {
            __m512i top=_mm512_maskz_permutexvar_epi32(0xfffe,order,last);
            top=_mm512_or_si512(_mm512_and_si512(top,lo),_mm512_set_epi32(
                0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,p[j]));
            if (j<16) last=_mm512_mask_mov_epi32(last,1u<<j,initial);
            auto key=_mm512_or_si512(_mm512_and_si512(last,hi),top);
            last=_mm512_mask_i32gather_epi32(_mm512_setzero_si512(),0xffff,key,undo,4);
            if (j>=15) {
                auto out=_mm512_maskz_compress_epi32(0x8000,last);
                p[j-15]=Byte(_mm_cvtsi128_si32(_mm512_castsi512_si128(out)));
            }
        }
    }
    scalar(p,size,border,count);
}

__attribute__((target("avx2"))) void avx2(
        Byte *p, size_t size, const int *border, size_t count) {
    const __m256i hi=_mm256_set1_epi32(0x3f00), lo=_mm256_set1_epi32(255);
    const __m256i order=_mm256_set_epi32(6,5,4,3,2,1,0,7);
    const __m256i index=_mm256_set_epi32(7,6,5,4,3,2,1,0);
    for (;count>=8;count-=8,border+=8) {
        __m256i last=_mm256_setzero_si256();
        const __m256i initial=_mm256_loadu_si256((const __m256i*)border);
        for (size_t j=0;j<size+7;++j) {
            auto top=_mm256_and_si256(_mm256_permutevar8x32_epi32(last,order),lo);
            top=_mm256_insert_epi32(top,p[j],0);
            if (j<8) last=_mm256_blendv_epi8(last,initial,
                _mm256_cmpeq_epi32(index,_mm256_set1_epi32(int(j))));
            auto key=_mm256_or_si256(_mm256_and_si256(last,hi),top);
            last=_mm256_i32gather_epi32(undo,key,4);
            if (j>=7) p[j-7]=Byte(_mm256_extract_epi32(last,7));
        }
    }
    scalar(p,size,border,count);
}

// Eight groups of 64 inverse time steps. Within a group each bit is one
// time step. Group g trails its predecessor by 127 diagonals, so it can
// take a full 64-bit input from the preceding block, without any shuffles
// between lanes in the inner loop.
__attribute__((always_inline)) inline size_t stagger(
        Byte *p, size_t size, const std::string &drive, size_t ticks) {
    // At diagonal d, bit r of lane g computes site d-127*g-r at
    // inverse stage 64*g+r. The last stage thus lags by 119 bytes.
    constexpr size_t lag = (127*7+63)/8;
    static_assert(lag%8==7);
    for (;ticks>=512;ticks-=512) {
        V512 first[8]{}, second[8]{};
        for (size_t g=0;g<8;++g) {
            for (size_t r=0;r<64;++r) {
                unsigned pair=drive[(ticks-1-64*g-r)%drive.size()]-'0';
                first[g][g] |= U(pair&1)<<r;
                second[g][g] |= U(pair>>1)<<r;
            }
        }
        V512 left{}, older{}, output{};
        for (size_t j=0;j<size+lag;j+=8) {
            U x=0;
            if (j<size) std::memcpy(&x,p+j,8); // Byte array has 16 bytes of padding.
            V512 in{__builtin_bswap64(x)};
            for (int g=1;g<8;++g) in[g]=output[g-1];
            output=V512{};
            for (size_t b=0;b<64;++b) {
                const size_t d=8*j+b;
                // Supply the two border sites just as a stage enters the row.
                if (d<=lag*8 && d%127<64) {
                    const int g=int(d/127);
                    V512 mask{};
                    mask[g]=U(1)<<(d%127);
                    left=(left&~mask)|(first[g]&mask);
                    older=(older&~mask)|(second[g]&mask);
                }
                V512 next=((left<<1)|(in>>63))^(left|older);
                output=(output<<1)|(next>>63);
                in<<=1;
                older=left;
                left=next;
            }
            if (j>=lag) {
                U x=__builtin_bswap64(output[7]);
                std::memcpy(p+j-lag,&x,8);
            } else if (j+8>lag) {
                // The first complete output byte lands at offset 119.
                p[0]=Byte(output[7]);
            }
        }
    }
    return ticks;
}

__attribute__((target("avx2"))) size_t wave256(
        Byte *p, size_t size, const std::string &drive, size_t ticks) {
    return stagger(p,size,drive,ticks);
}

__attribute__((target("avx512f"))) size_t wave512(
        Byte *p, size_t size, const std::string &drive, size_t ticks) {
    return stagger(p,size,drive,ticks);
}
#else
constexpr auto avx2=scalar, avx512=scalar;
#endif
} // namespace

int main(int argc,char **argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc!=2) throw std::invalid_argument("usage: preload_fast backend");
    std::string backend=argv[1], text, drive;
    auto compute=select_backend(backend,scalar,avx2,avx512);
    initialize();
    size_t ticks;
    if (!(std::cin>>ticks>>drive>>text) || ticks>std::numeric_limits<size_t>::max()/4 ||
        drive.find_first_not_of("0123")!=std::string::npos ||
        text.find_first_not_of("01")!=std::string::npos)
        throw std::invalid_argument("expected ticks, nonempty boundary and binary target");
    size_t size=(text.size()+7)/8;
    Bytes data(size+lanes);
    for (size_t j=0;j<text.size();++j)
        data[j/8]|=(text[text.size()-1-j]-'0')<<(7-j%8);
#ifdef X86_DISPATCH
    if (size>=128 && ticks>=512) {
        if (backend=="avx512") ticks=wave512(data.data(),size,drive,ticks);
        if (backend=="avx2") ticks=wave256(data.data(),size,drive,ticks);
    }
#endif
    // The remaining steps use the original start of the drive.
    auto pair=[&](size_t t){return drive[(ticks-1-t)%drive.size()]-'0';};
    std::vector<int> border(ticks/3);
    for (size_t t=0;t<border.size();++t)
        border[t]=(pair(3*t)<<8)|(pair(3*t+1)<<10)|(pair(3*t+2)<<12);
    compute(data.data(),size,border.data(),border.size());
    for (size_t t=3*border.size();t<ticks;++t) {
        int last=pair(t);
        for (size_t j=0;j<size;++j)
            data[j]=Byte(last=restore(last&3,data[j]));
    }
    std::cout << backend << '\n';
    for (size_t i=text.size(); i>0; --i)
        std::cout.put(char('0'+((data[(i-1)/8]>>(7-(i-1)%8))&1)));
    std::cout.put('\n');
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
