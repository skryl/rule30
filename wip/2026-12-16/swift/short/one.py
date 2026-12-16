from search import *
def width(off,masked=False):
 g=sets(off)[0]
 for taps in itertools.combinations(range(len(next(iter(g)))),3):
  for ps in itertools.product([0,15],repeat=len(taps)):
   table={}
   for r,k in g.items():
    t=tuple(r[i]^p for i,p in zip(taps,ps))
    if t==(10,)*3:table["T"]=k,t
    if t==(0,)*3 or masked:table["E"]=k,t
    if sorted(t)==[0,0,10] or masked and 10 in t:table['S']=k,t
    if sorted(t)==[0,0,8] or masked and 8 in t:table['H']=k,t
    if sorted(t)==[0,2,8] or masked and 2 in t and 8 in t:table['C']=k,t
   if len(table)==5:yield taps,ps,table
if __name__=='__main__':
 for off in range(-8,8):
  for mask in [False,True]:
   ans=next(width(off,mask),None)
   if ans: print(off,mask,ans);break
