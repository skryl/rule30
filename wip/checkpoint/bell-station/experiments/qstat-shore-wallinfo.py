exec(open('qstat-bbell-guardwall.py').read().rsplit('if __name__',1)[0]);exec(open('qstat-shore-walk.py').read().rsplit('if __name__',1)[0].replace('return i,n','return i,n, sum(at(0,i+z)<<(-z%n)for z in range(n)),at'))
def info(a,k=5):
 w=[(int(x),int(y))for x,y in zip(a[::2],a[1::2])];T=len(w);D=sum(b for h,b in w);V=D-T
 R=left(w,k,False)
 if not R:return
 i,n,W,at=R
 q=W
 for _ in w:q=step(q,n)
 if q!=rot(W,n,2*T-D):print('Invalid main propagation');return
 G=[];A=[];B=[]
 for op in (step,H,lambda x,n:rot(step(x,n),n,-1)):
  q=op(W,n);t=1;allones=x=W;anyone=W
  while q!=W:
   x&=q;anyone|=q;q=op(q,n);t+=1
  G.append(t);A.append(x.bit_count());B.append(n-anyone.bit_count())
 print('glide',T,V,'n',n,'w',i,'periods',G,'ones',A,'zeros',B,'key',a,flush=True)
 return W,n,at
if __name__=='__main__':
 for l in open(sys.argv[1]):
  if l.startswith('found'):
   info(l.split()[-1],int(sys.argv[2]))
