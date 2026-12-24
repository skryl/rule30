import Rule30.CouplerStripeRisePairRun

/-! The alarm round equals the exponent of the interval between
returns to the deepest marker. The existence argument proves the
observer keeps progressing for any number of preceding rounds. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {m n s t : Nat} {i j : Int}

theorem only (u : Threshold i m) (v : Threshold i n) : m=n := by
  obtain ⟨r,k⟩ := rank m
  obtain ⟨z,q⟩ := rank n
  have g := (v _ _ k).mp ((u _ _ k).mpr (Nat.le_refl _))
  have h := (u _ _ q).mp ((v _ _ q).mpr (Nat.le_refl _))
  omega

theorem Alarm.atRound (a : Alarm x m) (p : Pivot.Enabled x) (u : Last x i)
    (h : Threshold i n) : m=n := by
  obtain ⟨s,r,v⟩ := a
  obtain ⟨j,w,g⟩ := truth p r v
  exact only g (by rwa [equal w u])

theorem Alarm.bounded (a : Alarm x m) (p : Pivot.Enabled x) : ¬Wide x := by
  obtain ⟨s,r,v⟩ := a
  obtain ⟨_,g,_⟩ := truth p r v
  exact g.finite p

theorem reach (p : Pivot.Enabled x) (q : ∀j,j<m → ¬Alarm x j) :
    ∃s,Run x m s := by
  induction m with
  | zero => exact ⟨1,.start⟩
  | succ m ih =>
    obtain ⟨s,r⟩ := ih (fun j l => q j (by omega))
    rcases progress p r.pos m with v|⟨u,g⟩
    · exact False.elim (q m (by omega) ⟨s,r,v⟩)
    exact ⟨_,.step r g⟩

theorem exactRound (p : Pivot.Enabled x) (u : Last x i)
    (h : Threshold i n) (m : Nat) : Alarm x m ↔ m=n := by
  refine ⟨fun a => a.atRound p u h,?_⟩
  rintro rfl
  obtain ⟨s,r⟩ := reach (m:=m) p (fun j l a => by have := a.atRound p u h;omega)
  exact ⟨s,r,signal p r.pos u h⟩

theorem alarmIff (p : Pivot.Enabled x) : (∃m,Alarm x m) ↔ ¬Wide x := by
  constructor
  · rintro ⟨m,a⟩
    exact a.bounded p
  intro y
  obtain ⟨i,u⟩ := deepest p y
  obtain ⟨n,h⟩ := threshold i
  exact ⟨n,(exactRound p u h _).mpr rfl⟩

theorem forever (p : Pivot.Enabled x) (g : Wide x) (m : Nat) :
    ∃s,Run x m s ∧ ¬Halt x m s ∧ ∃t,Step x m s t := by
  obtain ⟨s,r⟩ := reach (m:=m) p (fun _ _ v => v.bounded p g)
  have h : ¬Halt x m s := fun v => Alarm.bounded ⟨s,r,v⟩ p g
  exact ⟨s,r,h,(progress p r.pos m).resolve_left h⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
