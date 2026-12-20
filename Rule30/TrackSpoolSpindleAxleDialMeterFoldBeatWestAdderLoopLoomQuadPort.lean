import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuad

/-!
Synthesize the controller six rays behind the active register.
The stream acquires a known pair at each relay, so the next
command becomes usable at the new address without a reload.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000

def input (a : Cmd) (p : Stream) := lower 3 (cat (pulses a) p)
def sample (x : Row) (t : Nat) (j : Int) : Panel := (read8 x t j,read8 x t (j+8))

structure Slot (x : Row) (t : Nat) (j : Int) (p : Stream) (r : Reg) : Prop where
  stream : Sends x t j p
  data : sample x t j=packed r

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {r : Reg} {a : Cmd} {w : List Op}

theorem Slot.raw (h : Slot x t j p r) :
    ray x t (j+8)=r.lo ∧ ray x t (j+16)=r.hi := by
  have l := congrArg (fun q:Panel=>bit q.1.2) h.data
  have u := congrArg (fun q:Panel=>bit q.2.2) h.data
  rw [show j+8=j+4+4 by omega,show j+16=j+8+4+4 by omega]
  exact ⟨l,u⟩

theorem sampleStep (x : Row) (t : Nat) (j : Int) :
    sample x (t+1) j=march (sample x t j) (port x t j) := by
  rw [sample,sample,step8,step8,march,show j+8=j+4+4 by omega]
  rw [nextPair x t (j+4)]
  rfl

theorem sweep (g : Feed x t j w) :
    sample x (t+w.length) j=w.foldl march (sample x t j) := by
  induction w generalizing t with
  | nil => rfl
  | cons q w ih =>
    rw [Feed] at g
    rw [List.length_cons,show t+(w.length+1)=t+1+w.length by omega,
      ih g.2,sampleStep,g.1,List.foldl_cons]

theorem lead (a : Cmd) (p : Stream) :
    let z := cat (pulses a) p
    z 0=(true,true) ∧ D z 0=zero ∧ D (D z) 0=zero := by
  obtain ⟨u,v,w⟩ := a
  cases u <;> cases v <;> cases w <;> exact ⟨rfl,rfl,rfl⟩

theorem Slot.fed (g : Slot x t j (input a p) r) :
    Sends x t (j+6) (cat (pulses a) p) := by
  let z := cat (pulses a) p
  obtain ⟨l,m,n⟩ := lead a p
  have f : port x t (j+2)=D (D z) 0 := by
    rw [n,port,show j+2-1=j+1 by omega]
    exact Prod.ext (congrArg (fun q:Panel=>q.1.1.1) g.data)
      (congrArg (fun q:Panel=>q.1.1.2.1) g.data)
  have h : port x t (j+2+2)=D z 0 := by
    rw [m,show j+2+2=j+4 by omega,nextPair]
    exact congrArg (fun q:Panel=>pair q.1.1) g.data
  have u : port x t (j+2+2+2)=z 0 := by
    rw [show z 0=(true,true) from l,port,show j+2+2+2-1=j+4+1 by omega,show j+2+2+2=j+4+2 by omega]
    exact Prod.ext (congrArg (fun q:Panel=>q.1.2.1) g.data)
      (congrArg (fun q:Panel=>q.1.2.2.1) g.data)
  have s : Sends x t j (D (D (D z))) := g.stream
  rw [show j+6=j+2+2+2 by omega]
  exact ((s.move f).move h).move u

theorem Slot.panel (g : Slot x t j p r) :
    sample x t (j+6)=pad r (ray x t (j+17)) (ray x t (j+18))
      (ray x t (j+19)) (ray x t (j+20)) (ray x t (j+21)) (ray x t (j+22)) := by
  have z := g.data
  simp only [sample,read8,read4,packed,low,entry,high,acc,Prod.mk.injEq] at z
  simp only [sample,read8,read4,pad,Prod.mk.injEq]
  simp only [Int.add_assoc] at z ⊢
  rcases z with ⟨⟨_,a,b,c,d⟩,⟨e,f,g,h⟩,i,k,l,m⟩
  exact ⟨⟨⟨c,d,e,f⟩,g,h,i,k⟩,⟨l,m,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
