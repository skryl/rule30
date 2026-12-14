#include "q4lib.h"
int main(){basin();FILE*f=fopen("q4basin.dat","wb");for(auto&A:K)fwrite(A.data(),1,N,f);fclose(f);}
