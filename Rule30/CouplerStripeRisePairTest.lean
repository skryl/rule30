import Rule30.CouplerStripeRisePairBeat
import Rule30.CouplerStripeRisePairVerdict

/-! Every round has a uniquely determined second scan and
comparison. The restart phase selects a new clock in the deeper
class. It need not remember which clock gave that depth. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def later (m s v : Nat) := s+shift m true v

def probe (x : Row) (m s k v : Nat) (a : Bool) :=
  read x (tick (later m s v)) k a

structure Test (x : Row) (m s k : Nat) (o : Ordering) : Prop where
  scans : ∃a v,Mark x s k a ∧ Wait m k true v ∧ probe x m s k v a=o

def Halt (x : Row) (m s : Nat) := ∃k,Test x m s k .eq

def Step (x : Row) (m s u : Nat) :=
  ∃k a v w b,Mark x s k a ∧ Wait m k true v ∧
    probe x m s k v a=(if b then .gt else .lt) ∧
    Wait m k b w ∧ u=resume m (later m s v) b w

variable {x : Row} {m s v k j u t : Nat} {a : Bool} {o f : Ordering}

theorem unique (h : Test x m s k o) (g : Test x m s j f) : k=j ∧ o=f := by
  obtain ⟨a,v,q,d,rfl⟩ := h.scans
  obtain ⟨b,w,r,e,rfl⟩ := g.scans
  obtain ⟨rfl,rfl⟩ := Track.unique q r
  rw [d.unique e]
  exact ⟨rfl,rfl⟩

theorem exclusive (h : Halt x m s) (g : Step x m s u) : False := by
  obtain ⟨k,z⟩ := h
  obtain ⟨j,a,v,w,b,r,e,o,_⟩ := g
  have t : Test x m s j (if b then .gt else .lt) := ⟨a,v,r,e,o⟩
  have y := (unique z t).2
  cases b <;> contradiction

theorem progress (p : Pivot.Enabled x) (l : 0<s) (m : Nat) :
    Halt x m s ∨ ∃u,Step x m s u := by
  obtain ⟨k,a,h⟩ := marked p l
  obtain ⟨v,q⟩ := wait m k true
  cases e : probe x m s k v a with
  | eq => exact Or.inl ⟨_,⟨a,v,h,q,e⟩⟩
  | gt =>
    obtain ⟨w,d⟩ := wait m k true
    exact Or.inr ⟨_,k,a,v,w,true,h,q,e,d,rfl⟩
  | lt =>
    obtain ⟨w,d⟩ := wait m k false
    exact Or.inr ⟨_,k,a,v,w,false,h,q,e,d,rfl⟩

theorem determined (h : Step x m s t) (g : Step x m s u) : t=u := by
  obtain ⟨k,a,v,w,b,r,e,o,f,rfl⟩ := h
  obtain ⟨j,c,y,z,i,q,d,a',m',rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := Track.unique r q
  obtain rfl := e.unique d
  have eq : b=i := by
    have z := o.symm.trans a'
    cases b <;> cases i <;> first | rfl | contradiction
  subst i
  rw [f.unique m']

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
