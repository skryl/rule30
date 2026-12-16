from two_feedback_search import path
from two_feedback_five import PACKETS
from pathlib import Path
kinds=['drop','branch','burst','low','idle','last']
codes=[283937,131186,165060,140420,148921,165060]
statesA=(0,2,1,3)
statesB=(0,4,1,3)
plans=[]
images=[]
for i,q in enumerate(codes):
 states=statesA if i<3 else statesB
 img=[]
 for s in states:
  w,n=PACKETS[s],8;t=[]
  for key in [q]+3*[140453]:
   rows,widths,p=path((w<<19)+key,n+19,13)
   w,n=rows[-1],widths[-1]
   t.append(f'({n},"{p}")')
  assert n>=8
  img.append(PACKETS.index(w&255))
  plans.append('['+','.join(t)+']')
 assert len(set(img))==4
 images.append('['+','.join(map(str,img))+']')
def choices(items):
 return '\n'.join(f'  | .{k} => {v}' for k,v in zip(kinds,items))
s='''import Rule30.PentaTollEyeAlarm

/-! A four-packet header emits up to two bits at a single
fixed site while preserving the entire pair and western tape. -/
namespace Rule30.Penta.Toll.Swift
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Chart (Pair)
open Packet Plan.Packed
set_option Elab.async false

inductive Key
  | drop | branch | burst | low | idle | last
  deriving DecidableEq

namespace Key

def code : Key → Nat
'''+choices(codes)+'''

def addr (k : Key) (p : Pair) :=
  match k with
  | .drop | .branch | .burst => Eye.state p.1 p.2
  | _ => Station.Mode.low.addr p

def seq (k : Key) := [k.code,140453,140453,140453]

def row : Key → List Five.State
'''+choices(images)+'''

def index : Key → Nat
'''+choices(range(len(kinds)))+'''

def result (k : Key) (p : Pair) := k.row[Chart.index p]!

def plan (k : Key) (p : Pair) : Dense.Steps := [
  '''+',\n  '.join(plans)+'''][4*k.index+Chart.index p]!

def early (k : Key) (p : Pair) : Bool :=
  match k with
  | drop | branch => false
  | low => true
  | idle => !p.2
  | burst | last => p.2

def late (k : Key) (p : Pair) : Bool :=
  match k with
  | drop | idle => false
  | branch => p.2 && p.1
  | low => p.2 && !p.1
  | burst | last => p.2

def packed (k : Key) (p : Pair) := join 1 19 k.code (Five.packet (k.addr p))

theorem safe (k : Key) : k.seq.all Dense.safe=true := by
  cases k <;> decide +kernel

theorem codeSafe (k : Key) : Dense.safe k.code=true := by
  have e := k.safe
  rw [seq,List.all_cons,Bool.and_eq_true] at e
  exact e.1

set_option maxHeartbeats 3000000 in
theorem checked (k : Key) (p : Pair) :
    Five.check (k.result p) k.seq (k.plan p) 8 (Five.packet (k.addr p))=true := by
  rcases p with ⟨_|_,_|_⟩ <;> cases k <;> decide +kernel

theorem raw (k : Key) (p : Pair) :
    (evolve (k.packed p) 5).testBit 13=k.early p ∧
    (evolve (k.packed p) 8).testBit 10=k.late p := by
  rcases p with ⟨_|_,_|_⟩ <;> cases k <;> decide +kernel

variable {x y : Row} {k : Key} {p : Pair}

theorem read (e : Five.Held x (Dense.load k.seq y) (k.addr p)) :
    run x 5 (-1)=k.early p ∧ run x 8 (-1)=k.late p := by
  have a := Routing.Op.readied (y:=Dense.load [140453,140453,140453] y)
    (Dense.shielded k.codeSafe) e.base
  have b : Has x (-19) 19 k.code := a.1
  have c := b.append (m:=8) e.data
  have u := c.after (m:=14) 5 (by decide)
  have v := c.after (m:=11) 8 (by decide)
  exact ⟨(u 13 (by decide)).symm.trans (k.raw p).1,(v 10 (by decide)).symm.trans (k.raw p).2⟩

theorem through (e : Five.Held x (Dense.load k.seq y) (k.addr p)) :
    Five.Held (Recurrent.frame x 4) y (k.result p) :=
  Five.run_all (s:=k.result p) (qs:=k.seq) (ps:=k.plan p) k.safe e.base e.data (k.checked p)

end Key
end Rule30.Penta.Toll.Swift
'''
Path('Rule30/PentaTollSwiftKey.lean').write_text(s)
