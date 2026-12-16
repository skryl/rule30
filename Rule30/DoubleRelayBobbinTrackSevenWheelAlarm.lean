import Rule30.DoubleRelayBobbinTrackSevenWheel

/-! The same data and enable column suffices for every seven-phase table. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {f : Program} {x : Row} {m n t : Nat} {u : Nat → Bool}

theorem holds (p : scan f u n=3) (l : n≤m) : scan f u m=3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => exact p
  | succ k ih => rw [←Nat.add_assoc,scan,ih (by omega),f.closed]

theorem sameData (g : Armed f x) (a : agrees x u) (n : Nat) :
    reg f x n=scan f u n := by
  induction n with
  | zero => rw [reg,scan,scan]
  | succ n ih =>
    rw [reg,scan,scan,←ih]
    by_cases p : reg f x n=3
    · change f.next _ (reg f x n) _ = _
      rw [p,f.closed,f.closed]
    rw [a n (by rw [(line g n).2,decide_eq_true p])]

theorem response (g : Armed f x) (a : agrees x u) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃n,t=1048576*n+15679 ∧ scan f u n=3 := by
  rw [sensor g]
  simp only [sameData g a]

theorem detected (g : Armed f x) (a : agrees x u) (dense : Bool) :
    (∃t,test count dense x t) ↔ ∃n,scan f u n=3 := by
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨n,_,q⟩ := (response g a _ _).mp p
    exact ⟨_,q⟩
  rintro ⟨n,p⟩
  exact ⟨_,(response g a _ _).mpr ⟨n,rfl,p⟩⟩

theorem repeats (g : Armed f x) (a : agrees x u) (dense : Bool) :
    (∃j,∀n,j≤n → test count dense x (1048576*n+15679)) ↔ ∃n,scan f u n=3 := by
  constructor
  · rintro ⟨j,p⟩
    exact (detected g a _).mp ⟨_,p j (Nat.le_refl _)⟩
  rintro ⟨j,p⟩
  exact ⟨j,fun n l => (response g a _ _).mpr ⟨n,rfl,holds p l⟩⟩

theorem stopped (g : Armed f x) (n : Nat) (dense : Bool) :
    enable x n=false ↔ test count dense x (1048576*n+15679) := by
  rw [(line g n).2,watch g _ _ _ (by decide)]
  simp

end Rule30.TrackChime.Seven.Wheel
