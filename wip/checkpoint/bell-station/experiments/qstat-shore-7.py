exec(open('qstat-shore-equiflow.py').read().rsplit('if __name__',1)[0]);
T=7;P=gate(T);W=eq(T,15+1)>>1

def scan(y,k,maxn=1000,trace=False):
 # W^{k} y, w is finite, repetitive in trailing side if desired.
 w=(W*((1<<(15*k))-1)//32767)|(y<<(15*k));wall=W*((1<<225)-1)//32767
 for t in range(maxn):
  j=0
  while ((w>>(15*j))&32767)==W:j+=1
  d=w>>(15*j);u=((d^W)&-(d^W)).bit_length()-1
  if trace and t<120:print(t,j,u,hex(d&0xfff),hex(d&0xfffff))
  if w&3==0:return t
  w=advance(w,T,P)
 return None
if __name__=='__main__':
 print(hex(W),hex(P))
 for y in [0,1,2,3,4,5,7,9,0xf,0x1f,0x3f,0xff]:print('y',hex(y),[scan(y,k,1300)for k in range(9)],flush=True)
