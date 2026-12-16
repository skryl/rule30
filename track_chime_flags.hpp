#pragma once
// Four independent Rule 30 suffixes and a finite auxiliary observer.
// Bit 126 is ray 14. The next bit to the west is one age older.
// The raw suffix is closed as all sites east of ray 14 start blank.
#include "simd.hpp"
#include <algorithm>
#include <array>
#include <iostream>

namespace {
using namespace simd;
constexpr int rows=4;
constexpr U rim=U(1)<<62;
struct Half {
    U raw[rows]{}, ref[rows]{}, marked[rows]{}, flag[3][rows]{}, watch[rows]{};
};
struct Board {
    Half half[2];
    bool bit(int i,int k,int slot) const {
        auto &s=half[k/64];
        U word=slot<3 ? s.flag[slot][i] : (s.raw[i]^s.ref[i]);
        return (word>>(k%64))&1;
    }
    int tag(int i,int k) const {
        for(int r=0;r<3;++r) if(bit(i,k,r)) return r;
        return -1;
    }
    void imprint(int t) {
        if(t>126) return;
        int k=126-t;
        auto &s=half[k/64];
        for(int i=0;i<rows;++i) s.ref[i] |= s.raw[i] & (U(1)<<(k%64));
    }
};

// Pack the high half of one row beside the low half in the AVX-512
// kernel. A masked swap carries raw voltages and flags between halves.
struct alignas(64) Bank { U data[8]{}; };
struct Packed {
    Bank raw,ref,seen,flag[3],watch;
    explicit Packed(const Board &b) {
        for(int h=0;h<2;++h) {
            auto &s=b.half[h];
            for(int i=0;i<rows;++i) {
                int k=i+rows*h;
                raw.data[k]=s.raw[i]; ref.data[k]=s.ref[i];
                seen.data[k]=s.marked[i]; watch.data[k]=s.watch[i];
                for(int r=0;r<3;++r) flag[r].data[k]=s.flag[r][i];
            }
        }
    }
    void save(Board &b) const {
        for(int h=0;h<2;++h) {
            auto &s=b.half[h];
            for(int i=0;i<rows;++i) {
                int k=i+rows*h;
                s.raw[i]=raw.data[k]; s.marked[i]=seen.data[k];
                for(int r=0;r<3;++r) s.flag[r][i]=flag[r].data[k];
            }
        }
    }
};
template<class V>
__attribute__((always_inline)) inline U advance(Board &b,U budget) {
    Packed p(b);
    constexpr int groups=8*sizeof(U)/sizeof(V);
    V raw[groups],ref[groups],seen[groups],a[groups],c[groups],d[groups],watch[groups],top[groups];
    Bank edge;
    for(int i=rows;i<2*rows;++i) edge.data[i]=rim;
    std::memcpy(raw,p.raw.data,64); std::memcpy(ref,p.ref.data,64);
    std::memcpy(seen,p.seen.data,64); std::memcpy(watch,p.watch.data,64);
    std::memcpy(a,p.flag[0].data,64); std::memcpy(c,p.flag[1].data,64);
    std::memcpy(d,p.flag[2].data,64); std::memcpy(top,edge.data,64);
    U tick=0;
    while(tick<budget) {
        V ar[groups],cr[groups],dr[groups];
        for(int i=0;i<groups;++i) {
            V diff=raw[i]^ref[i], mark=seen[i];
            ar[i]=((d[i]&mark)|(a[i]&~mark))&~diff;
            cr[i]=((a[i]&mark)|(c[i]&~mark))&~diff;
            dr[i]=((c[i]&mark)|(d[i]&~mark))&~diff;
            seen[i]|=(a[i]|c[i]|d[i])&diff;
        }
        V hit{};
        for(int i=0;i<groups;++i) {
            V y{},ka{},kc{},kd{};
            if constexpr(groups>1) {
                if(i<groups/2) {
                    y=raw[i+groups/2]; ka=ar[i+groups/2];
                    kc=cr[i+groups/2]; kd=dr[i+groups/2];
                }
            }
#ifdef X86_DISPATCH
            else {
                y=__builtin_shufflevector(raw[i],V{},4,5,6,7,8,9,10,11);
                ka=__builtin_shufflevector(ar[i],V{},4,5,6,7,8,9,10,11);
                kc=__builtin_shufflevector(cr[i],V{},4,5,6,7,8,9,10,11);
                kd=__builtin_shufflevector(dr[i],V{},4,5,6,7,8,9,10,11);
            }
#endif
            raw[i]^=(raw[i]>>1)|(raw[i]>>2)|(y<<62)|(y<<63);
            a[i]=(ar[i]>>1)|(ka<<63)|top[i];
            c[i]=(cr[i]>>1)|(kc<<63);
            d[i]=(dr[i]>>1)|(kd<<63);
            hit|=watch[i]&(a[i]|c[i]|d[i]);
        }
        ++tick;
        if(!empty_mask(hit)) break;
    }
    std::memcpy(p.raw.data,raw,64); std::memcpy(p.seen.data,seen,64);
    std::memcpy(p.flag[0].data,a,64); std::memcpy(p.flag[1].data,c,64);
    std::memcpy(p.flag[2].data,d,64);
    p.save(b);
    return tick;
}
U scalar(Board &b,U n) { return advance<U>(b,n); }
#ifdef X86_DISPATCH
__attribute__((target("avx2,popcnt"))) U avx2(Board &b,U n) {return advance<V256>(b,n);}
__attribute__((target("avx512f,popcnt"))) U avx512(Board &b,U n) {return advance<V512>(b,n);}
#else
constexpr auto avx2=scalar,avx512=scalar;
#endif
}
