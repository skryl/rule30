// Invert two moving Rule 30 time columns to reconstruct a western plate.
// The histories are little-endian. Each 64-bit word represents 64 ticks.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Column = std::vector<Word>;

Column pack(const std::string &s) {
    Column x((s.size()+63)/64);
    for (size_t j=0; j<s.size(); ++j)
        x[j/64] |= Word(s[j]=='1') << (j%64);
    return x;
}

int main() {
    int phase;
    std::string left, right, clock, key;
    if (!(std::cin >> phase >> left >> right >> clock >> key)) return 1;
    if (left.empty() || left.size()!=right.size() || clock.size()!=143 || key.empty() || phase<0 || phase>=143) return 2;
    const size_t t=left.size(), n=(t+63)/64;
    Column a=pack(left), b=pack(right), c(n);
    const Word mask=~Word(0) >> ((64-t%64)%64);
    std::string result;
    bool previous=false;
    for (size_t d=1; d<=31*t+key.size(); ++d) {
        phase=(phase+142)%143;
        char target = d<=key.size() ? key[key.size()-d] : clock[(92+143-d%143)%143];
        // Within a word, compute suffix parities in six vectorizable passes.
        for (size_t j=0; j<n; ++j) {
            Word x=a[j]|b[j];
            x^=x>>1; x^=x>>2; x^=x>>4; x^=x>>8; x^=x>>16; x^=x>>32;
            c[j]=x;
        }
        Word carry = target=='1' ? ~Word(0) : Word(0);
        for (size_t j=n; j-- > 0;) {
            c[j]^=carry;
            carry=0-(c[j]&1);
        }
        c.back()&=mask;
        result.push_back(char('0'+(c[0]&1)));
        b.swap(a); a.swap(c);
        // Stop only once two full histories agree with the evolving clock.
        bool equal=false;
        if (d>key.size() && result.back()==clock[phase]) {
            equal=true;
            for (size_t k=0;k<t;k++)
                if (((a[k/64]>>(k%64))&1)!=Word(clock[(phase+40*k)%143]=='1')) {
                    equal=false;
                    break;
                }
        }
        if (previous && equal) break;
        previous=equal;
    }
    std::reverse(result.begin(), result.end());
    std::cout << result << '\n';
}
