#pragma once
// Shared six-sweep table and direct checker for the two middle scans.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
using std::string;
using Paths = std::array<string,2>;
using Digits = std::array<int,2>;
constexpr int depth = 6, maxGroups = 20, maxLength = 20;

string shift(int q, string word) {
    for (char &c: word) c = char('0'+(c-'0'+q)%5);
    return word;
}

string repeat(const string &word, int n) {
    string out;
    for (int i=0; i<n; ++i) out += word;
    return out;
}

// Independent, uncompressed replay for completed candidates.
std::pair<string,string> drive(string phases, string w) {
    string row;
    for (char &p: phases) {
        row.clear();
        int q = p-'0';
        for (char d: w) {
            if (d=='3') q=(q+1)%5;
            else {
                int offset = d=='0' ? 0 : d=='2' ? 1 : 2;
                row += char('0'+(q+offset)%5);
                if (d=='4') row += char('0'+(q+3)%5);
            }
        }
        p=char('0'+q);
        w.swap(row);
    }
    return {phases,w};
}

// A column of up to six sweeps is a transducer with at most 5^6 states.
// Its table holds both the updated phases and the emitted word.
struct Entry { unsigned start; std::uint16_t next, len; };
struct Table {
    int height = 0;
    std::vector<std::array<Entry,5>> entries{1};
    string out = "01234";
    Table() {
        for (unsigned d=0; d<5; ++d) entries.front()[d]={d,0,1};
    }
    void build(const Table &tail) {
        height = tail.height+1;
        entries.resize(tail.entries.size()*5);
        out.clear();
        const string emit[5] = {"0","2","1","","23"};
        for (unsigned i=0; i<entries.size(); ++i) {
            for (unsigned d=0; d<5; ++d) {
                unsigned p=i%5, j=i/5;
                Entry &e=entries[i][d];
                e.start=out.size();
                for (char c: emit[d]) {
                    const Entry &r = tail.entries[j][(p+c-'0')%5];
                    out.append(tail.out,r.start,r.len);
                    j=r.next;
                }
                e.next=5*j+(p+(d==3))%5;
                e.len=out.size()-e.start;
            }
        }
    }
    string show(int i) const {
        string s;
        for (int j=0; j<height; ++j, i/=5) s+=char('0'+i%5);
        return s;
    }
};
Table tables[depth+1];

} // namespace
