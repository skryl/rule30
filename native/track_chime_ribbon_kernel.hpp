#pragma once
// Shared exact bit-parallel right-moving Rule 30 update.
#include "simd.hpp"

namespace ribbon {
using namespace simd;
using Update = void(*)(U*,U);
using I = std::int64_t;

template<class V>
__attribute__((always_inline)) inline void tick(U *p, U words) {
    constexpr U lanes=sizeof(V)/sizeof(U);
    for (U i=0; i<words; i+=lanes) {
        V x,y;
        std::memcpy(&x,p+i,sizeof(V));
        std::memcpy(&y,p+i+1,sizeof(V));
        V next=x ^ ((x>>1)|(y<<63)|(x>>2)|(y<<62));
        std::memcpy(p+i,&next,sizeof(V));
    }
}
inline void scalar(U *p,U words) { tick<U>(p,words); }
#ifdef X86_DISPATCH
__attribute__((target("avx2"))) inline void wide(U *p,U words) { tick<V256>(p,words); }
__attribute__((target("avx512f"))) inline void wider(U *p,U words) { tick<V512>(p,words); }
#else
inline constexpr auto wide=scalar, wider=scalar;
#endif

struct Limit {};
} // namespace ribbon
