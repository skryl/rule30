def read():
 for row in open('diagall.txt'):
  info,data=row.split(':')
  p,n,b,s=map(int,info.split())
  if b:yield p,set(map(int,data.split()))
def components(p,V):
 child={w:{w>>1,w>>1|1<<(p-1)}&V for w in V}
 parent={w:{2*w%(1<<p),(2*w+1)%(1<<p)}&V for w in V}
 def flood(x,F):
  q=[x];H={x}
  for u in q:
   for m in F[u]:
    if m not in H:q.append(m);H.add(m)
  return H
 seen=set()
 for w in sorted(V):
  if w not in seen:
   cand=flood(w,child)&flood(w,parent)
   seen.update(cand)
   if any(len(child[u]&cand)>1 for u in cand):
    yield cand,{u:child[u]&cand for u in cand}
if __name__=='__main__':
 for p,V in read():
  for W,C in components(p,V):
   print(p,len(W),sum(len(q)>1 for q in C.values()),list(W)[:15])
