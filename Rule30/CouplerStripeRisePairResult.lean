import Rule30.CouplerStripeRisePairEvent

/-! One probe at a time suffices to detect bounded marker
depth, with no supplied time bound. The observer reports exactly
once on bounded inputs, never on unbounded inputs. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {m s k t : Nat} {i : Int}

theorem reports (p : Pivot.Enabled x) : (∃t,Ring x t) ↔ ¬Wide x := by
  constructor
  · rintro ⟨_,_,_,_,f⟩
    exact f.alarm.bounded p
  intro h
  obtain ⟨_,a⟩ := (alarmIff p).mpr h
  obtain ⟨_,_,_,e⟩ := a.event
  exact ⟨_,_,_,_,e⟩

theorem same (p : Pivot.Enabled x) : (∃t,Ring x t) ↔ ∃t,Report x t := by
  rw [reports p]
  constructor
  · intro h
    apply Classical.byContradiction
    intro z
    exact h ((quietIff p).mp (fun t a => z ⟨t,a⟩))
  rintro ⟨u,v⟩ g
  exact (quietIff p).mpr g u v

theorem once (p : Pivot.Enabled x) (g : ¬Wide x) :
    ∃t,Ring x t ∧ ∀u,Ring x u → t=u := by
  obtain ⟨_,m,s,k,e⟩ := (reports p).mpr g
  refine ⟨_,⟨_,_,_,e⟩,?_⟩
  rintro u ⟨n,v,j,f⟩
  exact (e.unique f p).2.2.2

theorem position (p : Pivot.Enabled x) (e : Event x m s k t) :
    ∃a,Last x (spot k a) ∧ Threshold (spot k a) m := by
  obtain ⟨r,a,v,h,w,b,_⟩ := e
  have q := h.valid p r.pos
  have d : Apart m s (later m s v) := apart ..
  have l : 0<later m s v := by have := d.later;omega
  obtain ⟨j,y⟩ := visit p l
  have z := (correct p (k:=k) l (by have := q.1;omega) y a).2.1.mp b
  subst j
  exact ⟨a,finish p (r.invariant p q.2) y d⟩

theorem late (d : Nat) :
    ∃m i,d<m ∧ ↑d< -i ∧ Hole m i ∧
      (∃s k t,d<t ∧ Event (raise i) (m+1) s k t ∧ flight i=k) ∧
      (∀t,¬Ring (Depth.base true) t) ∧
      (∀x,Pivot.Enabled x → First x i → Alarm x (m+1)) := by
  obtain ⟨m,i,l,z,h,p,_⟩ := arbitrarilyLate (d+1)
  have b (y : Row) (v : Pivot.Enabled y) (g : First y i) : Alarm y (m+1) :=
    (exactRound v (h.locks v g) h.stride _).mpr rfl
  obtain ⟨s,k,t,e⟩ := (b _ p h.input.2).event
  obtain ⟨a,u,_⟩ := position p e
  have v := equal (h.locks p h.input.2) u
  refine ⟨m,i,by omega,by omega,h,⟨s,k,t,by have := e.late p;omega,e,?_⟩,
    fun t r => (reports Pivot.original).mp ⟨t,r⟩ seedWide,b⟩
  rw [v,time]

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
