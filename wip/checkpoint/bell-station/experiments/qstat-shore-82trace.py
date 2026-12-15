exec(open('qstat-shore-82.py').read().rsplit('if __name__',1)[0])
p=prep();g=flow(*p,0,mask=1<<24,tmax=6500,trace=True)
for t,j,v in g:
 if t%13:continue
 if t>0 and j-last==1 and (int(v,16)&0x7ffffff)==p[3]:
  if t-lastprint>=1300:print('sustained',t,j);lastprint=t
 else:
  if t<1700 or (j-t//13)%82==0:print(t,j,(t//13-j)%82,v)
  lastprint=t
 last=j
