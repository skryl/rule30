from collections import deque
for p in (12,24,48,96,192,384,768):
  f=(1<<p)-1
  def cycle(k):return sum(((int(c)>>k)&1)<<i for i,c in enumerate('213030303230'*(p//12)))
  s=(cycle(0),cycle(1))
  todo=deque([(s,0,0)])
  seen={s}
  depths=[0]*150
  while todo and len(seen)<850000:
    (a,b),w,n=todo.popleft()
    depths[n]+=1
    if a|b==f and a in (f//3,2*f//3):
      print('hit',p,n,bin(w),len(seen));break
    if n==149:continue
    c=a|b
    if c.bit_count()%2:continue
    u=1
    while u<p:
      c^=c<<u;u*=2
    c=(c<<1)&f
    for k,d in enumerate((c,c^f)):
      if (d,a) in seen:continue
      seen.add((d,a));todo.append(((d,a),w+(k<<n),n+1))
  else:
    print('miss',p,len(seen),depths[:14],max(i for i,k in enumerate(depths) if k))
