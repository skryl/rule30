C=[(11775,4096)]
for i in range(3000):
 a,b=C[-1]
 C.append(((a>>1|((a&1)<<14))^(a|b),a))
def q(t,i):return tuple((x>>(t%15))&1 for x in C[i+16])
V=[0]
for d in range(84):
 S={(a,b)for a in(0,1)for b in(0,1)}
 i=V[-1]
 while len(S)>1:
  S={(q(101-d,i)[0]^(a|b),a)for a,b in S}
  i+=1
 assert S=={q(100-d,i)}
 V.append(i)
print([V[p]for p in(30,31,54,84)])
print(hex(sum(v<<(d*10)for d,v in enumerate(V))))
