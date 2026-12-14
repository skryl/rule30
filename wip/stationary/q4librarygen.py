from q4partner import *
from quick_lifetime_boxes import pack
from pathlib import Path
def tf(v):return ['false','true'][v]
def name(j):return tf(j//2)+' '+tf(j%2)
def bank(S,w):return f'⟨{w},{len(S)},{pack(w,sorted(S))}⟩'
def route(A,B,c,w,z):
 r=sorted(B)
 def y(x,b):
  x|=b<<w
  return r.index(((x*2+c)^(x|x>>1))&((1<<z)-1))
 assert len(B)<128
 return pack(7,(y(x,b)for x in sorted(A)for b in(0,1)))
def path(name):return Path('library/Rule30/QuickLibrary'+name+'.lean')
with path('Roots').open('w') as f:
 def o(s=''):print(s,file=f)
 o('''import Rule30.QuickLibrary

/-!
The shallow and deep configurations share their first four bits.
Sites 8 and 15 supply the phase in the two positions.
-/
namespace Rule30.Quick.Seven.Library

def slot : Bool → Bool → Bank''')
 for j,A in enumerate(Roots):o(f'  | {tf(j//2)}, {tf(j%2)} => {bank(A,width[j])}')
 o('''
def target (v : Bool) : Bank :=
  ⟨16,(Sampler.front v 0).size,(Sampler.front v 0).bits⟩

theorem target_ok {v : Bool} {x : Nat} (h : Fits x (target v)) : Mixer.Good v x := h

def pick (g : Nat) (m v : Bool) := g.testBit (2*m.toNat+v.toNat)

def pulse (c q d : Nat) : Decade.Pair := (c.testBit d,q.testBit d)

def Gate (a : Wire) (g : Nat) := ∀ m v, Sends a (slot m v) (target (pick g m v))

end Rule30.Quick.Seven.Library''')
def generate(key,T,n,c,q,ty,family):
 M=len(T);binary=M==2
 with path(key).open('w') as f:
  def o(s=''):print(s,file=f)
  cmd=key.lower()
  funs=' → '.join(['Bool']*(1 if binary else 2))
  args='v' if binary else 'm v'
  argt='∀ v : Bool'if binary else '∀ m v : Bool'
  cases='cases v' if binary else 'cases m <;> cases v'
  hdr='target v'if binary else 'slot m v'
  o(f'''import Rule30.QuickLibraryRoots

/-! A complete prefix and edge certificate for a {n}-tick transport. -/
namespace Rule30.Quick.Seven.Library

def {cmd}Cmd := pulse {hex(c)} {hex(q)}
def {cmd} := Wire.of {n} {cmd}Cmd

namespace {key}

private def rows : {funs} → Nat → Bank''')
  for j,Y in enumerate(T):
   labels=(tf(j)if binary else name(j).replace(' ',', '))
   for i,(S,w) in enumerate(Y):
    o(f'  | {labels}, {i} => {bank(S,w)}')
  o('  | '+('_, ' if binary else '_, _, ')+'_ => ⟨0,0,0⟩')
  o(f'\nprivate def signs : {funs} → Nat → Nat')
  for j,Y in enumerate(T):
   labels=(tf(j)if binary else name(j).replace(' ',', '))
   for i,(S,w) in enumerate(Y[:-1]):
    Z,z=Y[i+1]
    o(f'  | {labels}, {i} => {route(S,Z,(c>>i)&1,w,z)}')
  o('  | '+('_, ' if binary else '_, _, ')+'_ => 0')
  o(f'''
set_option maxRecDepth 9000
set_option maxHeartbeats 10000000

private theorem table : {argt}, ∀ i : Fin {n},
    Link ({cmd}Cmd i.val) (rows {args} i.val) (rows {args} (i.val+1)) (signs {args} i.val) := by
  decide +kernel

theorem proof : {ty} := by
  intro {args}
  have a := verify (s:=rows {args}) (key:=signs {args}) (table {args})
  rw [show rows {args} 0={hdr} by {cases} <;> rfl,
    show rows {args} {n}={family} by {cases} <;> rfl] at a
  exact a

end {key}
end Rule30.Quick.Seven.Library''')
Y=rotation()
generate('Hold',[[(S,width[j])for S in U[:5]]for j,U in enumerate(Y)],4,7,0,'∀ m v, Sends hold (slot m v) (slot m (!v))','slot m (!v)')
for label,n,m,u,g in [('Pad',45,802695157,2592770,0),('Invert',15,0,0,1)]:
 k=30 if label=='Pad'else 0
 for i in range(k,n):
  j=(i-k+11)%15;m|=((11775>>j)&1)<<i;u|=((4096>>j)&1)<<i
 O=[]
 for v,V in enumerate(sm.KEYS):
  T=[(V,16)]
  for i in range(n):
   U=nextw(T[-1][0],m>>i&1,16,16);T.append((U,16))
  assert T[-1][0]<=sm.KEYS[v^g]
  T[-1]=(sm.KEYS[v^g],16)
  O.append(T)
 z='target (!v)'if g else 'target v';generate(label,O,n,m,u,'∀ v, Sends '+label.lower()+' (target v) ('+z+')',z)
jobs={};params=[]
for l in open('norm2.log').readlines()[1:]:
 b,s,a,n,c,q,w,e,i,g=map(int,l.split());key=(a,n,c,q,i,g)
 if key not in jobs:
  label='Bridge'+str(len(jobs));jobs[key]=label
  h,k,m,u,T=run(a,n,c,q);assert(g,i)==(h,k)
  O=[]
  for j,L in enumerate(T):
   V=[(U,max(16,width[j]-t))for t,U in enumerate(L)]
   V[-1]=(sm.KEYS[(g>>j)&1],16);O.append(V)
  generate(label,O,k,m,u,f'Gate {label.lower()} {g}',f'target (pick {g} m v)')
 params.append((b,w,jobs[key],g,e//6,e%6))
if __name__=='__main__':
 for row in params:print(*row)
