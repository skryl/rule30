import Rule30.DoubleRelayBobbinTrackSevenWheelPair

/-! The two-turn experiment starts with an empty register. Both data bits are physical samples of the same orbit. No intervening edit or preload is used. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {x : Row}

theorem initial (x : Row) : reg (pair 0 4) x 0=0 := rfl

theorem firstTurn (x : Row) :
    reg (pair 0 4) x 1=(if data x 0 then 1 else 0) := by
  rw [reg,scan]
  cases data x 0 <;> rfl

theorem secondTurn (x : Row) :
    reg (pair 0 4) x 2=3 ↔ data x 0=true ∧ data x 1=true := by
  rw [reg,scan,scan,scan]
  cases data x 0 <;> cases data x 1 <;> decide +kernel

theorem armBoth (a : Armed (pair 0 4) x) :
    enable x 0=true ∧ enable x 1=true ∧
      (enable x 2=false ↔ data x 0=true ∧ data x 1=true) := by
  rw [(line a 0).2,(line a 1).2,(line a 2).2,initial,firstTurn,decide_eq_false_iff_not,
    Classical.not_not,secondTurn]
  cases data x 0 <;> simp

theorem before (a : Armed (pair 0 4) x) (dense : Bool) (t : Nat) (l : t<2112831) :
    ¬test count dense x t := by
  rw [sensor a]
  rintro ⟨m,e,h⟩
  have k : m=0 ∨ m=1 := by omega
  rcases k with rfl|rfl
  · rw [initial] at h;exact (by decide : (0:State)≠3) h
  rw [firstTurn] at h
  have bad : (if data x 0 then (1:State) else 0) ≠ 3 := by cases data x 0 <;> decide
  exact bad h

theorem atTwo (a : Armed (pair 0 4) x) (dense : Bool) :
    test count dense x 2112831 ↔ data x 0=true ∧ data x 1=true := by
  rw [←secondTurn,show 2112831=1048576*2+15679 from rfl,watch a _ _ _ (by decide)]
  simp

theorem dual (a : Armed (pair 0 4) x) (b : data x 0=true) (c : data x 1=true)
    (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,2≤m ∧ t=1048576*m+15679 := by
  constructor
  · intro y
    have z : ¬t<2112831 := fun k => before a dense t k y
    obtain ⟨m,l,_⟩ := (sensor a _ _).mp y
    exact ⟨_,by omega,l⟩
  rintro ⟨m,l,rfl⟩
  rw [sensor a]
  exact ⟨_,rfl,holds ((secondTurn x).mpr ⟨b,c⟩) l⟩

end Rule30.TrackChime.Seven.Wheel
