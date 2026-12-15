exec(open('qstat-shore-nor.py').read().rsplit('if __name__',1)[0]);
def P(T):
 c=((1<<T)-1)^2;a=c;b=0;u=0
 for j in range(T):u=u*2+(a&1);a,b=cycle(a,T)^(a|b),a
 return u
for t in range(3,19):
 p=P(t);D=Counter((advance(x,t,p)%4,x%4==0)for x in range(1<<(t+2)))
 print(t,hex(p),[D[i,False]for i in range(4)],sum(v for (k,b),v in D.items()if b and not k),flush=True)
