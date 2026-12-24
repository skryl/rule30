import Rule30.CouplerStripeRisePairPass

/-! Start at the first clock. A round uses only a comparison and
two waits. Equality is a proof of a global bound, at a uniquely
determined round, on any permitted input. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

inductive Run (x : Row) : Nat → Nat → Prop
  | start : Run x 0 1
  | step {m s t : Nat} (r : Run x m s) (d : Step x m s t) : Run x (m+1) t

def Alarm (x : Row) (m : Nat) := ∃s,Run x m s ∧ Halt x m s

variable {x : Row} {m n s t u k : Nat} {i j : Int}

theorem Run.pos (a : Run x m s) : 0<s := by
  cases a with
  | start => decide
  | step _ d =>
    obtain ⟨_,_,_,g,y,v,_⟩ := separate d
    omega

theorem Run.unique (a : Run x m s) (b : Run x m t) : s=t := by
  induction a generalizing t with
  | start => cases b;rfl
  | step _ d ih =>
    cases b with
    | step y e =>
      obtain rfl := ih y
      exact determined d e

theorem Run.invariant (a : Run x m s) (p : Pivot.Enabled x) (b : Visit x (tick s) i) :
    Ready x m s i := by
  cases a with
  | start => exact ⟨by decide,b,fun n _ h _ => by omega⟩
  | step r d => exact next p r.pos d b

theorem truth (p : Pivot.Enabled x) (r : Run x m s) (v : Halt x m s) :
    ∃i,Last x i ∧ Threshold i m := by
  obtain ⟨k,h⟩ := v
  obtain ⟨a,y,g,d,e⟩ := h.scans
  have b := g.valid p r.pos
  have z : Apart m s (later m s y) := apart ..
  have l : 0<later m s y := by have := z.later;omega
  obtain ⟨j,q⟩ := visit p l
  have c := (correct p (k:=k) l (by have := b.1;omega) q a).2.1.mp e
  subst j
  exact ⟨_,finish p (r.invariant p b.2) q z⟩

theorem signal (p : Pivot.Enabled x) (l : 0<s) (g : Last x i)
    (h : Threshold i m) : Halt x m s := by
  obtain ⟨k,a,b⟩ := marked p l
  obtain ⟨y,d⟩ := wait m k true
  have q := b.valid p l
  have e : Apart m s (later m s y) := apart ..
  have f : 0<later m s y := by have := e.later;omega
  obtain ⟨j,u⟩ := visit p f
  refine ⟨k,⟨a,y,b,d,(correct p f (by have := q.1;omega) u a).2.1.mpr ?_⟩⟩
  obtain ⟨r,z⟩ := rank m
  obtain ⟨v,w⟩ := e
  have := (h m r z).mpr (Nat.le_refl _)
  have := g.2 _ ⟨_,l,q.2⟩
  exact (Stop.compare p q.2 u w z).2.2.mpr (by omega)

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
