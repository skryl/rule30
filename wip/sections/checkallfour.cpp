#include <cstdio>
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <set>
#include <string>
#include <iostream>
int main(){
    std::string l;
    uint64_t count=0;
    std::set<uint64_t> maps,indices;
    while(std::getline(std::cin,l)){
      if(l[0]<'0'||l[0]>'1') continue;
      unsigned t,u,v,n;
      unsigned long long w;
      assert(std::sscanf(l.c_str(),"%u %u %u %llx %u",&t,&u,&v,&w,&n)==5);
      assert(u<128&&v<128&&t<2&&w<(1ull<<48)&&n);
      assert(indices.insert(u|(v<<7)|(t<<14)).second);
      alignas(64) uint64_t x[16],out[16];
      for(unsigned i=0;i<16;i++){
        x[i]=w*64+4+((i&12)<<2)+(i&3);
        const unsigned m=(i&8)?v:u;
        out[i]=x[i]^((t<<5)|((m&1)<<4)|(((m>>(1+((i>>2)&1)))&1)<<1)|((m>>(3+((i>>2)&1)+(i&2)))&1));
      }
      for(int k=0;k<512;k++)
        for(int i=0;i<16;i++)x[i]^=(x[i]>>1)|(x[i]>>2);
      uint64_t f=0;
      unsigned image=0;
      for(int i=0;i<16;i++){
        assert(x[i]==out[i]);
        unsigned y=(x[i]&3)|((x[i]>>2)&12);
        image|=1<<y;
        f|=uint64_t(y)<<(4*i);
      }
      assert(image==65535 && maps.insert(f).second);
      count+=16;
    }
    assert(count==524288 && maps.size()==32768);
    std::cout << count << " physical outputs correct, " << maps.size() << " distinct permutations.\n";
}
