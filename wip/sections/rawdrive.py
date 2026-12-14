from phasesingle import E
def run(y,p):
 for _ in range(p):y=E(y)
 return y
def write(n,d=0,p=32):
 out=[]
 for v in range(8):
  s=0xa4|d<<13|n<<14|((v&1)<<4)|((v>>1)&1)<<1|(v>>2)
  z=run(s,p)
  if z&0x1fec!=0xa4:return None
  x=((z>>4)&1)|((z>>1)&1)<<1|(z&1)<<2
  out.append((x-v)%8)
 return out[0] if all(u==out[0] for u in out) else None
def advance(n,d,t):
 v=run(n<<1|d,t)
 return v>>1,v&1
if __name__=='__main__':
 for d in [0,1]:
  print('initial',d,write(0,d))
  for t in range(32,401,32):
   q,r=advance(1<<(2*t-1),d,t)
   print('driver',t,d,hex(q&65535),r,write(q,r))
