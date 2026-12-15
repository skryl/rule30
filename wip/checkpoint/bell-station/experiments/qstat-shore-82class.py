exec(open('qstat-shore-82.py').read().rsplit('if __name__',1)[0]); W,n,m,X,T=prep();
def advance(w,p):
 x=(w<<12)|spread(W,n,12,-p-12)
 for _ in range(13):x^=(x>>1)|(x>>2)
 return x
def lower(w,p):
 x=(w<<26)|spread(W,n,26,-p-26)
 for _ in range(13):x^=(x>>1)|(x>>2)
 return (x^spread(W,n,14,-p-14))&((1<<14)-1)
def summary(p):
 b=1-(W>>(-p%n)&1);D=Counter();Z=[]
 for x in range(b,1<<15,2):
  f=lower(x,p)
  if not f:
   a=advance(x,p);D[int((a&1)==b)]+=1
   if (a&1)==b:Z.append(x)
  else:D[-(15-(f&-f).bit_length())]+=1
 if D[1]>7000 or p in [7,0,6,5]:print(p,'bit',b,'count',len(Z),D.most_common(6))
 return Z
if __name__=='__main__':
 for p in range(n):summary(p)
