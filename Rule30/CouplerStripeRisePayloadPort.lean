import Rule30.CouplerStripeRisePayloadReply

/-! Test a specific port of the record token, not merely the
time of a report. The orientation distinguishes two adjacent
markers that have the same flight time and data address. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Port (x : Row) (t : Nat) (i : Int) :=
  ∃s k a,spot k a=i ∧ Waiting x s k a t ∧ Tie x k a t

variable {x : Row} {k n m t : Nat} {i : Int}

theorem Port.result (p : Pivot.Enabled x) (y : Port x t i) : Last x i := by
  obtain ⟨s,k,a,rfl,w,g⟩ := y
  exact sound p w g

theorem Port.report (y : Port x t i) : Report x t := by
  obtain ⟨s,k,a,_,w,g⟩ := y
  exact ⟨s,k,a,w,g⟩

theorem via (p : Pivot.Enabled x) (h : Last x i) (a : Report x t) :
    Port x t i := by
  obtain ⟨s,j,b,w,g⟩ := a
  exact ⟨s,j,b,equal (sound p w g) h,w,g⟩

theorem off (h : Hole m (slot k)) (f : Rise.Patch x k n)
    (q : x (slot k)=false) (l : 0<t) :
    ¬Visit x (tick t) (slot k) := by
  have e : Shared (slot k) x seed := by
    intro j b
    by_cases v : j=slot k
    · rw [v,q,seed,Depth.origin _ _ (Flow.negative k)]
    exact Flow.outside f _ (by omega)
  intro y
  have g := y.first
  have u := e.after (tick t)
  have z : First (right seed (tick t)) (slot k) :=
    ⟨g.neg,(u _ (Int.le_refl _)).symm.trans g.bit,fun j b v =>
      (u _ (by omega)).symm.trans (g.clear _ b v)⟩
  obtain ⟨j,v,w⟩ := Track.factor t l
  obtain ⟨a,r⟩ := rank j
  have d := (observed Pivot.original l z)
  rw [w] at d
  exact h.missing ⟨j,by rwa [d.unique (r.occurs v)]⟩

theorem exactPort (l : 8≤k) (h : Hole m (slot k)) (f : Rise.Patch x k n) :
    Port x (date m (slot k)) (slot k) ↔ x (slot k)=true := by
  have p := Rise.input l f
  constructor
  · intro y
    obtain ⟨s,e,v⟩ := (y.result p).1
    cases q : x (slot k) with
    | false => exact False.elim (off h f q e v)
    | true => rfl
  intro b
  have d := set f b
  exact via p (h.locks p d) (h.alarm p d).2.1

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
