import Rule30.GridRevisitMajorityTrailPhaseTwin

/-!
The two extra inputs are single sites independent of each other and all phase choices. The moving output is a raw cell of a common finite row with blank exteriors.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Phase
variable {u v : List Bool} {k : Nat} {a b c d : Bool}

def size (u : List Bool) := span u.length+2
def seed (u : List Bool) (a c : Bool) := RingScan.row (dual u a c dark)

theorem size_le (u : List Bool) : size u≤2^u.length+3 := by
  unfold size;have h:=width u.length;omega

theorem cells (u : List Bool) (a c : Bool) (s : Tape) :
    dual u a c s (span u.length)=a ∧ dual u a c s (span u.length+1)=c := by
  rw [dual,Rec.concat,if_pos (by omega),Rec.concat,if_pos (by omega),pair,read,board,
    Rec.concat,if_neg (by omega)]
  exact ⟨rfl,rfl⟩

theorem except (u : List Bool) (a c b d : Bool) (s : Tape)
    (i : Nat) (l : i≠span u.length) (r : i≠span u.length+1) :
    dual u a c s i=dual u b d s i := by
  rw [dual,dual,Rec.concat,Rec.concat]
  split
  · rw [pair,pair,board,board,Rec.concat,Rec.concat,
      if_pos (by omega),if_pos (by omega),core,core,
      ←reaches _ _ i (by omega),←reaches _ _ i (by omega)]
  rfl

theorem pins (u : List Bool) (a c : Bool) :
    seed u a c (-↑(span u.length))=a ∧ seed u a c (-↑(span u.length)-1)=c := by
  rw [show -↑(span u.length)-1= -↑(span u.length+1:Nat) by omega]
  simpa [seed,RingScan.row] using cells u a c dark

theorem unchanged (u : List Bool) (a c b d : Bool) (j : Int)
    (l : j≠ -↑(span u.length)) (r : j≠ -↑(span u.length)-1) :
    seed u a c j=seed u b d j := by
  rw [seed,seed,RingScan.row,RingScan.row]
  split
  · rfl
  exact except _ _ _ _ _ _ _ (by omega) (by omega)

theorem blank_ends (u : List Bool) (a c : Bool) (j : Int)
    (l : j≤ -↑(size u) ∨ 0<j) : seed u a c j=false := by
  rw [seed,RingScan.row]
  split
  · rfl
  unfold size at l
  rw [dual,Rec.concat,if_neg (by omega)];rfl

def ray (x : Row) (t i : Nat) := Rule30.run x t (↑t-↑i)

theorem last (u : List Bool) (a c : Bool) (t : Nat) :
    ray (seed u a c) t (span u.length+1)=steps (pair u a c) t (span u.length+1) := by
  have e:=Machine.Fixed.tickSame (x:=dual u a c dark) (y:=pair u a c)
    (n:=span u.length+2) (fun _ w=>if_pos w) t (span u.length+1) (by omega)
  rw [←run_eq,atTime,Cascade.frame,Int.zero_add] at e
  exact e

theorem physical (h : u.length=k+1) (f : v.length=k+1) (l : 0<k)
    (ne : (u,a,c)≠(v,b,d)) : ∃t,t≤2^(u.length+1) ∧
    ray (seed u a c) t (span u.length+1) ≠ ray (seed v b d) t (span v.length+1) := by
  obtain ⟨t,w,e⟩ := visible h f l ne
  refine ⟨t,by rw [h];exact w,?_⟩
  rw [last,last,h,f,span]
  exact e

end Trail.Phase

end Rule30.Grid.Revisit.Majority
