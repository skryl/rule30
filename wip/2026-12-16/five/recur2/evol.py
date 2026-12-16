from station import *
Y='00100';O='00000'
def frame(i,a,b,g=False):
 s=['00100','01000','10000','01000'][i]
 t='00000' if g else ''
 return ((s if not a else t)*1094 + (s if not b else t)*361 + stage(i)+(s if a else t)*1094+(s if b else t)*361)
def trailer(i):return ''.join(W[(i-j)%4]for j in range(3))
def side(i,a=0,b=0):return frame(i,a,b)+trailer(i)
def sw(p,w):return ''.join(TABLE[(p+j)%5]for j,v in enumerate(w)if v=='1')
Xs=[668+7275,689+7275,656+7275,628+7275]
Us=[800+7275,730+7275,672+7275,635+7275]
for i in range(4):
 w=side(i);x=Xs[i];assert w[x]=='1';w=w[:x]+'0'+w[x+1:]
 p=PHASES[i];ct=0;hist=set();peaks=[];seen=[]
 for n in range(500):
  if n<16:seen.append((len(w),p,w[Xs[(i+n)%4]] if Xs[(i+n)%4]<len(w) else '-'))
  if not w or (p,w) in hist:break
  hist.add((p,w));peaks.append(len(w));ct+=len(w);w,p=sw(p,w),(p+len(w))%5
 print(i,n,len(w),max(peaks),ct,'seen',seen)
