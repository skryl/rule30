import Rule30.DoubleRelayBobbinTrackSevenPendulumActive
import Rule30.DoubleRelayBobbinTrackSevenWheelPair

/-! The logical reader takes only even turns. A completed pair
causes a pulse on the subsequent odd turn and then resets. -/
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
open Wheel (previous)
open Beat (latest)

def mask (u : Nat → Bool) (n : Nat) := if n%2=0 then u n else false

variable {a b : Nat} {x : Row}

theorem armed (a b : Nat) (s : State) (r : Phase) (u : Bool) (l : s.val<2) :
    update a b r s u=4 ↔ u=true ∧ r.val=b ∧ s=1 := by
  have h : s=0 ∨ s=1 := (by decide +kernel : ∀v : State,v.val<2 → v=0 ∨ v=1) s l
  rcases h with rfl|rfl <;> cases u <;> by_cases j : r.val=b <;> simp [update,j] <;> split <;> decide

theorem reset (d : a≠b) (s : State) (r q : Phase) (u v : Bool) (l : s.val<2) :
    update a b q (update a b r s u) v=1 ↔
      (if u then r.val=a else s=1) := by
  have h : s=0 ∨ s=1 := (by decide +kernel : ∀v : State,v.val<2 → v=0 ∨ v=1) s l
  rcases h with rfl|rfl <;> cases u <;> by_cases i : r.val=a <;>
    by_cases j : r.val=b <;> first | omega | simp [update,i,j,d,Ne.symm d]

theorem waiting (d : a≠b) (u : Nat → Bool) (n : Nat) :
    scan a b u (2*n)=1 ↔ previous a (mask u) (2*n) := by
  induction n with
  | zero => simp [scan,previous,latest]
  | succ n ih =>
    have l := (orientation a b u (2*n)).mpr (by omega)
    have z : mask u (2*n+1)=false := if_neg (by omega)
    have e : mask u (2*n)=u (2*n) := if_pos (by omega)
    rw [show 2*(n+1)=2*n+1+1 by omega,scan,scan,reset d _ _ _ _ _ l,ih,
      previous,Beat.low z]
    cases h : u (2*n) with
    | true =>
      rw [Beat.hit (e.trans h)]
      exact Iff.rfl
    | false =>
      rw [Beat.low (e.trans h)]
      exact Iff.rfl

theorem produced (d : a≠b) (u : Nat → Bool) (n : Nat) :
    scan a b u (2*n+1)=4 ↔ mask u (2*n)=true ∧
      Wheel.date (2*n)%7=b ∧ previous a (mask u) (2*n) := by
  have l := (orientation a b u (2*n)).mpr (by omega)
  rw [scan,armed _ _ _ _ _ l,waiting d,
      show mask u (2*n)=u (2*n) from if_pos (by omega)]
  exact Iff.rfl

theorem scheduled (d : a≠b) (u : Nat → Bool) (m : Nat) :
    scan a b u m=4 ↔ ∃n,m=2*n+1 ∧ mask u (2*n)=true ∧
      Wheel.date (2*n)%7=b ∧ previous a (mask u) (2*n) := by
  constructor
  · intro h
    have := orientation a b u m
    rw [h] at this
    have r : m=2*(m/2)+1 := by omega
    exact ⟨_,r,(produced d _ _).mp (r ▸ h)⟩
  rintro ⟨n,rfl,k⟩
  exact (produced d _ _).mpr k

theorem firing (g : Armed a b x) (d : a≠b) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃n,t=2097152*n+1064255 ∧ data x (2*n)=true ∧
      Wheel.date (2*n)%7=b ∧ previous a (mask (data x)) (2*n) := by
  rw [sensor g]
  constructor
  · rintro ⟨m,e,h⟩
    obtain ⟨n,rfl,k,u,v⟩ := (scheduled d _ _).mp h
    rw [mask,if_pos (by omega)] at k
    exact ⟨n,by omega,k,u,v⟩
  rintro ⟨n,e,h,u,v⟩
  exact ⟨2*n+1,by omega,(produced d _ _).mpr ⟨by rw [mask,if_pos (by omega)];exact h,u,v⟩⟩

end Rule30.TrackChime.Seven.Pendulum
