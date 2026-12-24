import Rule30.CouplerStripeRisePairTest
import Rule30.CouplerStripeRisePairMotion

/-! The observer never needs overlapping scans. It chooses the
correct residue class for the next round solely from the verdict. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {m s t u k v w : Nat} {i j : Int} {b : Bool}

theorem physical (m s v : Nat) (b : Bool) :
    tick (s+shift m b v)=tick s+weight m*beats b v := by
  rw [(sizes m).2.2.2,shift,tick,tick,tick,Nat.mul_add,Nat.mul_assoc]

theorem elapsed (m t w : Nat) (b : Bool) :
    tick (resume m t b w)=tick (t+shift m b w)+weight m+width (m+1) := by
  have z := (double m).2.2
  have u := (sizes m).2.2.2
  unfold resume tick
  unfold tick at u
  omega

theorem restart (h : Wait m k b w) (t : Nat) :
    tick t+3*k<tick (t+shift m b w) ∧
    tick (t+shift m b w)<tick (resume m t b w) ∧ t<resume m t b w := by
  have d := h.separate t
  have l := elapsed m t w b
  have e := sizes m
  have z : tick (t+shift m b w)<tick (resume m t b w) := by omega
  exact ⟨d,z,by unfold tick at d z;omega⟩

theorem separate (h : Step x m s u) :
    ∃k t v,s<t ∧ t<v ∧ v<u ∧ tick s+3*k<tick t ∧ tick t+3*k<tick v ∧
      tick u=tick v+weight m+width (m+1) ∧ ∃a,Mark x s k a := by
  obtain ⟨k,a,v,w,b,r,e,_,f,rfl⟩ := h
  have z := apart m s v
  have d := restart f (later m s v)
  refine ⟨k,later m s v,later m s v+shift m b w,z.later,?_,?_,
    e.separate s,d.1,elapsed ..,a,r⟩
  · have := d.1;unfold tick at this;omega
  have := d.2.1;unfold tick at this;omega

theorem next (p : Pivot.Enabled x) (l : 0<s) (h : Step x m s u)
    (z : Visit x (tick u) j) : Ready x (m+1) u j := by
  obtain ⟨k,a,v,w,b,r,e,o,f,rfl⟩ := h
  have d : Apart m s (later m s v) := apart ..
  have q := r.valid p l
  have u := d.later
  obtain ⟨i,y⟩ := visit p (show 0<later m s v by omega)
  have g := correct p (k:=k) (by omega) (by have := q.1;omega) y a
  apply proceed p q.2 y d z
  cases b with
  | true => exact Or.inl ⟨g.2.2.mp o,retain ..⟩
  | false => exact Or.inr ⟨g.1.mp o,replace ..⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
