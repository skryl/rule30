#define main Old
#include "fixed_scc.cpp"
#undef main
int main(int argc,char**argv){
 int W=atoi(argv[1]),P=atoi(argv[2]);unsigned C=atoi(argv[3]);
 Clock c(W,P,C);c.run();c.log();
}
