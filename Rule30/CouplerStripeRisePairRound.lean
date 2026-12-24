import Rule30.CouplerStripeRiseLimitResult

/-! Compare two visits an odd number of beats apart. The
shallower marker fixes the rank. The next round can start at any
later beat of opposite parity to that shallower visit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Apart (m s t : Nat) := ∃v,t=s+unit m v

def Beyond (m : Nat) (i : Int) :=
  ∀n j,n<m → Rank n j → i<j

structure Ready (x : Row) (m s : Nat) (i : Int) : Prop where
  pos : 0<s
  visit : Visit x (tick s) i
  past : Beyond m i

variable {x : Row} {s t u m n : Nat} {i j r : Int}

theorem Apart.later (h : Apart m s t) : s<t := by
  obtain ⟨v,rfl⟩ := h
  have := positive m v
  omega

theorem advance (p : Pivot.Enabled x) (a : Visit x (tick s) i)
    (q : Rank m i) (d : Apart m s u) (b : Visit x (tick u) j) :
    Ready x (m+1) u j := by
  have l := d.later
  obtain ⟨v,e⟩ := d
  have g := (Stop.compare p a b e q).2.1.mpr rfl
  refine ⟨by omega,b,?_⟩
  intro n r v k
  have := k.farther q (by omega)
  omega

theorem proceed (p : Pivot.Enabled x) (a : Visit x (tick s) i)
    (b : Visit x (tick t) j) (d : Apart m s t)
    (c : Visit x (tick u) r) (w : i<j ∧ Apart m t u ∨ j<i ∧ Apart m s u) :
    Ready x (m+1) u r := by
  obtain ⟨v,e⟩ := d
  obtain ⟨z,q⟩ := rank m
  have g := Stop.compare p a b e q
  rcases w with ⟨l,h⟩|⟨l,h⟩
  · exact advance p b (by rwa [(g.1.mp l).2]) h c
  exact advance p a (by rwa [g.2.1.mp l]) h c

theorem finish (p : Pivot.Enabled x) (a : Ready x m s i)
    (b : Visit x (tick t) i) (d : Apart m s t) :
    Last x i ∧ Threshold i m := by
  obtain ⟨v,e⟩ := d
  obtain ⟨r,q⟩ := rank m
  have g : r<i := (Stop.compare p a.visit b e q).2.2.mp rfl
  have f : ∀n j,Rank n j → (j<i ↔ m≤n) := by
    intro n j k
    constructor
    · intro l
      by_cases z : n<m
      · have := a.past n j z k
        omega
      omega
    intro l
    have := q.farther k l
    omega
  refine ⟨(last p ⟨_,a.pos,a.visit⟩).mpr ?_,f⟩
  rintro ⟨n,k⟩
  have z := f n i k
  have := a.past n i (by omega) k
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
