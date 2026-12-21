import Rule30.GridRevisitMajorityTrailPhaseGate

/-!
One freely supplied operand is enough to extend every phase word. It stays physically independent of every phase bit and evolves under the old word's signal each tick.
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
variable {x y s : Tape} {u v : List Bool} {k p r i n t : Nat} {a b : Bool}

def core (u : List Bool) (a : Bool) := load u (fun _=>a)
def board (u : List Bool) (a : Bool) (s : Tape) :=
  Rec.concat (core u a) (span u.length+1) s

theorem read (u : List Bool) (a : Bool) (s : Tape) : board u a s (span u.length)=a := by
  rw [board,Rec.concat,if_pos (by omega),core,load,Rec.concat,if_neg (by omega)]

theorem bare (u : List Bool) (a b : Bool) (s : Tape) :
    board u a s=RingScan.replace (board u b s) (span u.length) a := by
  funext i
  by_cases e : i=span u.length
  · rw [e,read,RingScan.replace,if_pos rfl]
  rw [RingScan.replace,if_neg e,board,board,Rec.concat,Rec.concat]
  split
  · rw [core,core,←reaches _ _ i (by omega),←reaches _ _ i (by omega)]
  rfl

theorem retained (u : List Bool) (a : Bool) (s : Tape) (t : Nat) :
    ∀i<span u.length,steps (board u a s) t i=steps spike (time u+t) i := by
  rw [steps_add]
  apply Machine.Fixed.tickSame
  intro i hi
  rw [board,Rec.concat,if_pos (by omega),core,←reaches _ _ i hi]
  rfl

theorem tick (u : List Bool) (h : u.length=k+1) (a : Bool) (s : Tape) (t : Nat) :
    steps (board u a s) (t+1) (span u.length)=
      (steps (board u a s) t (span u.length) ^^ pulse k (time u+t)) := by
  have r := retained u a s t
  have l := positive k
  rw [h,span] at r
  rw [h,span,steps,pulse]
  have w (x : Tape) : push x (pin k+1)=(x (pin k+1) ^^ (x (pin k) || x (pin k-1))) := by
    obtain ⟨i,p⟩ := Nat.exists_eq_add_of_le (show 1≤pin k from l)
    rw [Nat.add_comm] at p
    rw [p,push]
    simp
  rw [w,r (pin k) (by omega),r (pin k-1) (by omega)]

theorem different_core (h : u.length=k+1) (f : v.length=k+1) (l : 0<k)
    (ne : (u,a)≠(v,b)) : ∃j,j≤2^(k+1) ∧
    steps (core u a) j (pin k+1)≠steps (core v b) j (pin k+1) := by
  have lead (w : List Bool) (z : Bool) (m : w.length=k+1) :
      ∀t,steps (core w z) t (pin k+1)=steps (board w z dark) t (span w.length) := by
    intro t
    have p : span w.length=pin k+1 := by rw [m,span]
    rw [←p]
    exact Machine.Fixed.tickSame (n:=span w.length+1) (fun _ g=>(if_pos g).symm) t _ (by omega)
  by_cases q : a=b
  · subst b
    have d : time u≠time v := fun y=>ne (by rw [unique_time (h.trans f.symm) y])
    have e := small u
    have i := small v
    rw [h] at e;rw [f] at i
    have sep : ∃j,j<2^(k+1) ∧ pulse k (time u+j)≠pulse k (time v+j) := by
      by_cases c : time u<time v
      · exact unique_pulse _ l c i
      obtain ⟨j,g,r⟩ := unique_pulse _ l (by omega : time v<time u) e
      exact ⟨j,g,Ne.symm r⟩
    obtain ⟨j,w,r⟩ := sep
    by_cases c : steps (core u a) j (pin k+1)=steps (core v a) j (pin k+1)
    · refine ⟨j+1,w,?_⟩
      rw [lead u a h j,lead v a f j] at c
      rw [lead u a h,lead v a f,tick u h,tick v f,c]
      exact fun eq=>r (Bool.xor_right_inj.mp eq)
    exact ⟨j,by omega,c⟩
  refine ⟨0,Nat.zero_le _,?_⟩
  rw [lead u a h,lead v b f,steps,steps,read,read]
  exact q

theorem actuate (h : u.length=k+1) (f : v.length=k+1) (l : 0<k)
    (ne : (u,a)≠(v,b)) (s : Tape) :
    ∃t : Tape,∃m j,∃c : Bool,span u.length+138≤m ∧ m≤span u.length+139 ∧
      j≤2^u.length+85 ∧ served (board u a t) s m j c ∧ served (board v b t) s m j (!c) := by
  obtain ⟨d,w,e⟩ := different_core h f l ne
  have low := positive k
  obtain ⟨t,m,j,z,p,g,mx,x,y⟩ := bridge (n:=pin k+1+1) (d:=d) (x:=core u a) (y:=core v b)
    (by omega) e s
  simp only [board,h,f,span]
  exact ⟨t,m,j,z,by omega,by omega,by omega,x,y⟩

end Trail.Phase

end Rule30.Grid.Revisit.Majority
