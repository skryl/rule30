import Rule30.CouplerStripeSwitchDistance
import Rule30.CouplerStripeQuartetSignalWest

/-! A flip at the first mismatching site forces new clocks to
appear. The argument allows arbitrary western data provided the
prefix repeats. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Clock (Returns bound)

structure Mark (x : Row) (i : Int) (s p : Nat) : Prop where
  pos : 0<p
  prior : Returns x (i-1) s p
  flip : ∀t,s≤t → ray x (t+p) i=(!ray x t i)

variable {x : Row} {i : Int} {s p : Nat}

theorem active (h : ∀t,1900≤t → Break x i t) : Mark x i 1900 7 := by
  refine ⟨by decide,(h _ (Nat.le_refl _)).1,fun t l => ?_⟩
  exact (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ (h t l).2

theorem Mark.twice (a : Mark x i s p) : Returns x i s (p+p) := by
  have f : Returns x (i-1) s (p+p) := by simpa only [Nat.mul_two] using a.prior.times 2
  intro j l
  by_cases v : j=i
  · rw [v,←Nat.add_assoc,a.flip _ (by omega),a.flip _ (by omega),Bool.not_not]
  exact f j (by omega)

theorem Mark.guard (a : Mark x i s p) (t : Nat) (l : s≤t) :
    ray x t (i-1)=false := by
  cases v : ray x t (i-1)
  · rfl
  have f := a.flip (t+1) (by omega)
  rw [show t+1+p=t+p+1 by omega,Carrier.advance,Carrier.advance x t,
    a.prior.later l _ (by omega),a.prior.later l _ (by omega),v] at f
  simp [localRule] at f

theorem Mark.disagree (a : Mark x i s p) {t : Nat} {j k : Int} (l : s≤t)
    (e : i≤j) (v : k<j) : ¬Quartet.Signal.Prefix x x t t j k 0 := by
  intro m
  have q := m.west i e
  have g := q p (Nat.zero_le _)
  have r := q 0 (Nat.zero_le _)
  rw [Nat.add_zero] at r
  rw [a.flip t l,r,a.prior.later l _ (by omega)] at g
  exact (show ∀b : Bool,(!b)≠b by decide) _ g

def key (x : Row) (i : Int) (t q z : Nat) :=
  Plan.Packed.pack (fun r =>
    if r<q then ray x (t+r) (i+↑z-1) else ray x (t+(r-q)) (i+↑z)) (2*q)

theorem Mark.boundary (a : Mark x i s p) (q : Nat) (v : 0<q) (u : Nat) :
    ¬Returns x (i+↑(bound q)) u q := by
  intro z
  let t := u+s
  have per (j : Int) (l : j≤i+↑(bound q)) (r : Nat) :
      ray x (t+(r+q)) j=ray x (t+r) j := by
    rw [←Nat.add_assoc]
    exact z.later (by unfold t;omega) j l
  obtain ⟨k,j,e,b,c⟩ := Cascade.duplicate (bound q) (key x i t q)
    (fun _ => Plan.Packed.pack_lt _ _)
  apply a.disagree (j:=i+↑j) (k:=i+↑k) (t:=t) (by unfold t;omega) (by omega) (by omega)
  have same (r : Nat) : ray x (t+r) (i+↑j-1)=ray x (t+r) (i+↑k-1) ∧
      ray x (t+r) (i+↑j)=ray x (t+r) (i+↑k) := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      by_cases w : r<q
      · have f := congrArg (fun n : Nat => n.testBit r) c.symm
        have g := congrArg (fun n : Nat => n.testBit (r+q)) c.symm
        simp [key,Plan.Packed.pack_bit,w,show r<2*q by omega,show r+q<2*q by omega,
          show ¬r+q<q by omega] at f g
        exact ⟨f,g⟩
      have h := ih (r-q) (by omega)
      rw [show r=r-q+q by omega,per _ (by omega),per _ (by omega),
        per _ (by omega),per _ (by omega)]
      exact h
  exact ⟨fun r _ => (same r).2,fun r _ => (same r).1⟩

end Rule30.WriteChain.Switch.Tower
