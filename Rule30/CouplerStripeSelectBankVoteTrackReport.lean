import Rule30.CouplerStripeSelectBankVoteTrackDecision
import Rule30.CouplerStripeSelectBankVoteTrackCapture

/-! The record token has time to collect both
answers before another flag can reach it. Every accepted ride
on the plain seed is identified with exactly one far rank. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {s t m k n d : Nat} {i : Int} {a u v : Bool}

theorem separated (h : Pivot.Enabled x) (c : Clock x s) (g : Clock x t) (l : s<t) :
    s+131072≤t := by
  obtain ⟨r,_,e⟩ := (exactClock h _).mp c
  obtain ⟨j,_,f⟩ := (exactClock h _).mp g
  unfold index at e f
  omega

theorem quiet (h : Pivot.Enabled x) (c : Clock x s) (l : s+k<t) (e : t≤s+k+9) :
    ¬Meets x k a t := by
  intro y
  obtain ⟨r,v,f⟩ := source y
  have := separated h c f.1 (by omega)
  omega

theorem within (f : Capture x t i a u v d) : beginAt t a+d+1≤t+9 := by
  have e := f.bounded
  cases a <;> simp [beginAt] <;> omega

def Report (x : Row) (s k : Nat) (a u v : Bool) :=
  Follow x s k a ∧ ∃d,Capture x (s+k) (post k a (s+k)) a u v d

theorem output (h : Rise.At m k a) (f : Rise.Patch x k n) :
    Report x (Rise.pulse m) k a (Rise.first x (Rise.pulse m) k a)
      (Rise.second x (Rise.pulse m) k a) :=
  ⟨follow h f,capture (Rise.input h.1 f) (atTime (Rise.input h.1 f) m) h.1
    (Rise.lifted h f)⟩

theorem exactReport (s k : Nat) (a u v : Bool) :
    Report (Depth.base true) s k a u v ↔
      (∃m,s=Rise.pulse m ∧ Rise.At m k a) ∧
      u=Rise.first (Depth.base true) s k a ∧
      v=Rise.second (Depth.base true) s k a := by
  constructor
  · rintro ⟨f,d,h⟩
    obtain ⟨m,rfl,z⟩ := (exactVisit ..).mp f
    obtain ⟨w,g⟩ := (output z (Rise.original k 0)).2
    exact ⟨⟨m,rfl,z⟩,(fixed h g).2⟩
  rintro ⟨⟨m,rfl,z⟩,rfl,rfl⟩
  exact output z (Rise.original k 0)

end Rule30.WriteChain.Select.Bank.Vote.Track
