import Rule30.DoubleRelayBobbinTrackSevenSpareRun

/-! The quiet bypass drops an input request exactly when both input
values cause the same update. The alarm bypass is permanent. -/
namespace Rule30.TrackChime.Seven.Spare
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase date)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {f : Program} {x : Row} {m n t : Nat} {u : Nat → Bool}

theorem holds (p : scan f u n=4) (l : n≤m) : scan f u m=4 := by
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
    change f.next _ (reg f x n) _ = _
    cases e : enable x n with
    | true => rw [a n e]
    | false =>
      rw [service g] at e
      rw [quiet_at _ _ _ _ e,quiet_at _ _ _ (u n) e]

theorem response (g : Armed f x) (a : agrees x u) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃n,t=1048576*n+15679 ∧ scan f u n=4 := by
  rw [sensor g]
  simp only [sameData g a]

theorem detected (g : Armed f x) (a : agrees x u) (dense : Bool) :
    (∃t,test count dense x t) ↔ ∃n,scan f u n=4 := by
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨n,_,q⟩ := (response g a _ _).mp p
    exact ⟨_,q⟩
  rintro ⟨n,p⟩
  exact ⟨_,(response g a _ _).mpr ⟨n,rfl,p⟩⟩

theorem repeats (g : Armed f x) (a : agrees x u) (dense : Bool) :
    (∃j,∀n,j≤n → test count dense x (1048576*n+15679)) ↔ ∃n,scan f u n=4 := by
  constructor
  · rintro ⟨j,p⟩
    exact (detected g a _).mp ⟨_,p j (Nat.le_refl _)⟩
  rintro ⟨j,p⟩
  exact ⟨j,fun n l => (response g a _ _).mpr ⟨n,rfl,holds p l⟩⟩

theorem bypass (g : Armed f x) (n : Nat) (dense : Bool) :
    enable x n=false ∧ ¬test count dense x (1048576*n+15679) ↔
      reg f x n=(f.quiet (phase n)).castSucc := by
  rw [service g,watch g _ _ _ (by decide)]
  have h : ∀k : Fin 4,∀s : State,
      active (swap k s)=false ∧ ¬(s=4 ∧ 15679=15679) ↔ s=k.castSucc := by decide +kernel
  exact h _ _

theorem bypass_alarm (g : Armed f x) (n : Nat) (dense : Bool)
    (h : test count dense x (1048576*n+15679)) :
    enable x n=false ∧ data x n=false := by
  rw [watch g _ _ _ (by decide)] at h
  rw [sampled g,service g,h.1]
  have q : ∀k : Fin 4,active (swap k 4)=false := by decide +kernel
  rw [request,q]
  exact ⟨rfl,rfl⟩

end Rule30.TrackChime.Seven.Spare
