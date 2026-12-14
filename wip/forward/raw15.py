from kit15 import *
M='000001100101111001011100011'
def replies(ws):
 d=defaultdict(list)
 for w in ws:
  g=act(w);assert g
  for i,q in enumerate(C):d[g[i]].append(val(w,q)[2])
 r=[]
 for j in range(len(w)):
  if all(len(set(z[j]for z in y))==1 for y in d.values()):
   r.append((j,''.join(d[i][0][j]for i in range(5))))
 return r
if __name__=='__main__':
 print(replies(W))
 for w in open('near15.log'):
  if w.rstrip().endswith(' 4'):
   h=w.split()[0];print(h,act(h),replies(W+(h,)))
