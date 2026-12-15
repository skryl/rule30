exec(open('qstat-shore-82class.py').read().rsplit('if __name__',1)[0]);
def outcomes(p,d=5):
 pre=spread(W,n,26,-p-26);w=spread(W,n,14,-p-14);D={x:Counter() for x in range(1<<d)};M=(1<<d)-1
 for x in range(1<<(14+d)):
  z=(x<<26)|pre
  for _ in range(13):z^=(z>>1)|(z>>2)
  q=(z^w)&((1<<14)-1)
  b=(15-(q&-q).bit_length())if q else 0
  D[x&M][-b if b else (z>>14)&M]+=1
 return D
def show(p,d=4):
 D=outcomes(p,d)
 for x in range(1<<d):print(f'{x:x}',len(D[x]),[(q if q<0 else hex(q),n)for q,n in D[x].most_common(6)])
if __name__=='__main__':show(7)
