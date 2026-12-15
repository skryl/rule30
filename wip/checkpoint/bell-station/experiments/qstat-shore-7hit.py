exec(open('qstat-shore-7.py').read().rsplit('if __name__',1)[0]);
def survey(k=10000,cap=1200):
 r=Random(122);A=Counter();B=[]
 for _ in range(k):
  y=r.getrandbits(150)<<2;n=path((y<<15)|W,T,P,cap);A[n]+=1
  if not B or n>B[-1][0]:B.append((n,hex(y)))
 print(A.most_common(15));print('max',B[-6:]);print('tail',sorted(A.items())[-12:])
if __name__=='__main__':survey()
