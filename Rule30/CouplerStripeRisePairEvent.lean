import Rule30.CouplerStripeRisePairExact

/-! The final tie returns to the origin at a definite physical
tick. Every permitted execution has at most one such event. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Event (x : Row) (m s k t : Nat) :=
  Run x m s ∧ ∃a v,Mark x s k a ∧ Wait m k true v ∧
    probe x m s k v a=.eq ∧ t=tick (later m s v)+3*k

def Ring (x : Row) (t : Nat) := ∃m s k,Event x m s k t

variable {x : Row} {m n s u k j t r : Nat}

theorem Event.alarm (e : Event x m s k t) : Alarm x m := by
  obtain ⟨q,a,v,h,w,b,_⟩ := e
  exact ⟨_,q,k,⟨_,_,h,w,b⟩⟩

theorem Alarm.event (h : Alarm x m) : ∃s k t,Event x m s k t := by
  obtain ⟨s,g,k,q⟩ := h
  obtain ⟨a,v,u,w,b⟩ := q.scans
  exact ⟨s,k,_,g,a,v,u,w,b,rfl⟩

theorem Event.unique (e : Event x m s k t) (f : Event x n u j r)
    (p : Pivot.Enabled x) : m=n ∧ s=u ∧ k=j ∧ t=r := by
  have d := e.alarm
  obtain ⟨y,h,g⟩ := d
  obtain ⟨i,z,w⟩ := truth p h g
  obtain rfl := f.alarm.atRound p z w
  obtain ⟨h,a,v,b,c,_,rfl⟩ := e
  obtain ⟨g,i,l,y,q,_,rfl⟩ := f
  obtain rfl := h.unique g
  obtain ⟨rfl,rfl⟩ := Track.unique b y
  rw [c.unique q]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Run.lower (h : Run x m s) : m<s := by
  induction h with
  | start => decide
  | step _ v ih =>
    obtain ⟨_,_,_,g,d,r,_⟩ := separate v
    omega

theorem Event.order (e : Event x m s k t) (p : Pivot.Enabled x) :
    m<s ∧ 8≤k ∧ ∃r,tick s+3*k<tick r ∧ t=tick r+3*k := by
  obtain ⟨h,a,v,b,c,_,rfl⟩ := e
  exact ⟨h.lower,(b.valid p h.pos).1,_,c.separate _,rfl⟩

theorem Event.late (e : Event x m s k t) (p : Pivot.Enabled x) : m<t := by
  obtain ⟨a,b,r,c,g⟩ := e.order p
  unfold tick at c g
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
