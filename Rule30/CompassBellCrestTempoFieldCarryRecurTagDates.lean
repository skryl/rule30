import Rule30.CompassBellCrestTempoFieldCarryRecurTagFamily

/-! There are arbitrarily many possible absolute first report
dates at one fixed input length. The corresponding controls have
the same periodic zero suffix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
open Pulse (Word)

theorem unmodified (n q : Nat) (b : Bool) (t : Nat) :
    signal (run (seed (family n q b))) t ↔ t=anchor n+45 ∧ b=true := by
  let w := family n q b
  have p : amended (emits (menu w) false) (n+1) false false=emits (menu w) false := by
    funext j
    rw [amended]
    split
    · rfl
    simp [flip]
  have g := diagnostic n q b false false t
  dsimp only at g
  rw [seed,(edited _ _ _ _).pair,p] at g
  rw [seed,(independent _ _).pair]
  simpa only [flip,Bool.xor_false] using g

theorem timing (n q : Nat) (b : Bool) (t : Nat) :
    reports (seed (family n q b)) t ↔ t=149221*(n+1)+40519 ∧ b=true := by
  simp only [reports,unmodified,anchor,period]
  constructor
  · rintro ⟨_,⟨rfl,g⟩,p⟩; exact ⟨by omega,g⟩
  rintro ⟨h,g⟩
  exact ⟨_,⟨rfl,g⟩,by omega⟩

theorem dates (m i : Nat) (h : i≤m) :
    let w := family i (m-i) true
    let v := family i (m-i) false
    w.length=m+2 ∧ v.length=m+2 ∧
    (∀t,reports (seed w) t ↔ t=149221*(i+1)+40519) ∧
    (∀t,¬reports (seed v) t) ∧
    (∀e f t,signal (trace (seed w) (i+1) e f) t ↔ t=anchor i+45 ∧ e=f) := by
  simp only [size,timing,diagnostic]
  refine ⟨by omega,by omega,by simp,by simp,?_⟩
  intro e f t
  cases e <;> cases f <;> simp [flip]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
