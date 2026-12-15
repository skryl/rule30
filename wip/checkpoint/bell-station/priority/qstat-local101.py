from compass import stock
def G(x):return x^((x>>1)|(x>>2))
FA={67874500368965083586>>(6*j)&63 for j in range(11)}
print(FA)
N=1800;off=2*N+10;M=120+2*N+40
BG=[sum(stock(i-off)<<i for i in range(off+M))]
for _ in range(N): BG.append(G(BG[-1]))
def classify(*ps):
 x=BG[0]
 for p in ps:x ^= 1<<(off+p)
 for t,y in enumerate(BG):
  d=x^y
  if not d:return ('none',t)
  k=(d&-d).bit_length()-1; p=k-off;u=(95+p+11*t)%101
  if u==93 and (x>>(k-3))&31==17: return 'R',t,p
  if u==98 and ((x>>(k-3))&((1<<25)-1)==20123965) and x>>(k+22)&63 in FA:return 'L',t,p
  x=G(x)
 return ('?',t,p)
if __name__=='__main__':
 S=[classify(i) for i in range(101)]
 print(''.join(p[0] for p in S))
 print(''.join(str(stock(i)) for i in range(101)))
 print('L',[(s[1],i,stock(i))for i,s in enumerate(S)if s[0]=='L'])
 print('R',[(s[1],i,stock(i))for i,s in enumerate(S)if s[0]=='R'])
 R=[]
 for i,s in enumerate(S):
  if s[0]!='L':continue
  for j in range(i+1,i+101):
   u=S[j%101]
   if u[0]!='L':continue
   w=classify(i,j)
   if w[0]=='R':R.append((max(s[1],u[1],w[1]),i,j,stock(i),stock(j),s,u,w))
 print(len(R))
 for v in sorted(R)[:30]:print(v)
