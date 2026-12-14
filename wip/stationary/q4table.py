def groups(file):
 j=t=None
 for l in open(file):
  p=l.split()
  if p[0]=='DATA':j,t=map(int,p[1:]);continue
  if p[0].startswith('MIX'):continue
  a,n,c,q,m=map(int,p);yield j,t,a,n,c,q,m
def summary(file):
 V={}
 for j,t,a,*cmd in groups(file):V.setdefault(j,{}).setdefault(t,set()).add(a)
 for j,d in V.items():
  all=set.union(*d.values());print(j,''.join(format(a,'x')for a in sorted(all)),[''.join(format(a,'x')for a in sorted(S))for S in d.values()])
if __name__=='__main__':
 import sys
 for f in sys.argv[1:]:summary(f)
