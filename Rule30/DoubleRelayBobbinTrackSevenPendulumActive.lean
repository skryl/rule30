import Rule30.DoubleRelayBobbinTrackSevenPendulumRun
import Rule30.TrackChimeCycle

/-! The same two register columns alternate unconditionally. At each
seven-turn handoff the entire west is unchanged and each of these
columns has changed, independently of the data and alarm history. -/
namespace Rule30.TrackChime.Seven.Pendulum
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase)
open Spare (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {a b : Nat} {x : Row}

theorem alternates (a b : Nat) (r : Phase) (s : State) (v : Bool) :
    (update a b r s v).val<2 ↔ 2≤s.val := by
  have h : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 := by decide +revert +kernel
  rcases h with rfl|rfl|rfl|rfl|rfl <;> cases v <;>
    simp only [update] <;> repeat' first | split | decide | contradiction

theorem orientation (a b : Nat) (u : Nat → Bool) (n : Nat) :
    (scan a b u n).val<2 ↔ n%2=0 := by
  induction n with
  | zero => rw [scan];decide
  | succ n ih => rw [scan,alternates];omega

theorem bit (s : State) :
    let i := codeOf s
    20<Holly.Home.Sixteen.span i ∧ (code i).testBit 11=decide (2≤s.val) ∧
      (code i).testBit 20=decide (2≤s.val) := by decide +revert +kernel

theorem oscillator (g : Armed a b x) (n : Nat) :
    run x (1048576*n) 11=decide (n%2=1) ∧ run x (1048576*n) 20=decide (n%2=1) := by
  have f := (visit g n).word
  obtain ⟨l,u,v⟩ := bit (reg a b x n)
  have e : decide (2≤(reg a b x n).val)=decide (n%2=1) := by
    have h : (reg a b x n).val<2 ↔ n%2=0 := orientation a b (data x) n
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    omega
  have r := f 11 (by omega)
  have s := f 20 l
  rw [Int.zero_add] at r s
  exact ⟨r.symm.trans (u.trans e),s.symm.trans (v.trans e)⟩

theorem listening (g : Armed a b x) (n : Nat) : enable x (2*n)=true := by
  have h : (reg a b x (2*n)).val<2 :=
    (orientation a b (data x) (2*n)).mpr (by omega)
  rw [service g]
  have k : ∀s : State,s.val<2 → Spare.request layout 0 s=true := by decide +kernel
  exact k _ h

theorem active (g : Armed a b x) : Cycle.Active x 7340032 := by
  refine ⟨by decide,?_,?_⟩
  · intro i l
    have f := (visit g 7).base i l
    rw [show control a b 7=control a b 0 from periodic 0] at f
    exact f.trans (g.base i l).symm
  intro n
  refine ⟨11,by decide,by decide,?_⟩
  rw [show 7340032*n+7340032=1048576*(7*n+7) by omega,
    show 7340032*n=1048576*(7*n) by omega,(oscillator g _).1,(oscillator g _).1]
  intro z
  have := Bool.eq_iff_iff.mp z
  rw [decide_eq_true_eq,decide_eq_true_eq] at this
  omega

end Rule30.TrackChime.Seven.Pendulum
