import Rule30.TrackRideWest

/-! The ordinary row eleven ticks before transfer to the register.
Two possible 77-cell windows suffice. The western half is identical
and both eastern continuations remain unconstrained. -/
namespace Rule30.TrackRide
open TrackBrake (iterate)
open RightMemory (Ready)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def card (b : Bool) := if b then 0x1442f1e71312521cb4e7 else 0x110bc79c4c12521cb4e7
def Dock (x : Row) (b : Bool) := front x 0=stock ∧ Field x (-29) 0 77 (card b)

variable {x : Row} {b : Bool}

theorem word_of (n u : Nat) (j : Int) (l : u<2^n)
    (p : ∀i : Fin n,x (j+↑i.val)=u.testBit i.val) : Center.Reverse.word x j n=u := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i<n
  · rw [Center.word_bit x j a];exact p ⟨i,a⟩
  have t := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt a)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _) t),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l t)]

theorem Dock.ready (h : Dock x b) : Ready (run x 11) (-3) b := by
  refine RightMemory.ready.mpr ⟨supplied h.1,?_⟩
  have w := h.2.advance 11
  unfold RightMemory.Window
  cases b
  · simp only [Bool.false_eq_true,if_false]
    right;right
    apply word_of _ _ _ (by decide)
    intro i
    rw [w.at_site (38+i.val) _ (by omega) (by omega) (by omega)]
    exact (show ∀i : Fin 4,(iterate (card false) 11).testBit (38+i.val)=
      (13:Nat).testBit i.val by decide +kernel) i
  rw [if_pos rfl]
  apply word_of _ _ _ (by decide)
  intro i
  rw [w.at_site (38+i.val) _ (by omega) (by omega) (by omega)]
  exact (show ∀i : Fin 13,(iterate (card true) 11).testBit (38+i.val)=
    (4521:Nat).testBit i.val by decide +kernel) i

theorem Dock.cells (h : Dock x b) :
    let y := run x 11
    y 6=b ∧ y 3=b ∧ y 8=(!b) ∧ y 36=b ∧ run y 5 9=b ∧ run y 5 2=b := by
  have q := h.2.advance 11
  have r := q.advance 5
  dsimp only
  rw [q.at_site 46 6 (by decide) (by decide) (by decide),
    q.at_site 43 3 (by decide) (by decide) (by decide),
    q.at_site 48 8 (by decide) (by decide) (by decide),
    q.at_site 76 36 (by decide) (by decide) (by decide),
    r.at_site 54 9 (by decide) (by decide) (by decide),
    r.at_site 47 2 (by decide) (by decide) (by decide)]
  cases b <;> decide +kernel

private theorem ticks : ∀b : Bool,∀t : Fin 17,
    (∀i : Fin 25,(iterate (card b) t.val).testBit (16+i.val+t.val)=mark.testBit i.val) ↔
    t.val=16 ∧ b=false := by decide +kernel

theorem Dock.criterion (h : Dock x b) (s : Nat) :
    alarm.fires (run x s) ↔ s=16 ∧ b=false := by
  by_cases l : s<17
  · rw [fires,←show _ ↔ s=16 ∧ b=false from ticks b ⟨s,l⟩]
    apply forall_congr'
    intro i
    rw [(h.2.advance s).at_site (16+i.val+s) _ (by omega) (by omega) (by omega)]
  apply iff_of_false _ (by intro e;omega)
  intro r
  obtain ⟨t,rfl⟩ : ∃t,s=11+t := ⟨s-11,by omega⟩
  rw [run_add] at r
  have z := appointment h.ready t r
  omega

theorem Dock.cancel (h : Dock x false) :
    run x 11 8=true ∧ alarm.fires (run x 16) ∧ ¬alarm.fires (run (TrackGraft.flip (run x 11) 8) 5) := by
  refine ⟨h.cells.2.2.1,(h.criterion _).mpr ⟨rfl,rfl⟩,fun g => ?_⟩
  have r := ((h.2.advance 11).edit 48 8 (by decide)).advance 5
  have v := end_bit g
  rw [r.at_site 56 11 (by decide) (by decide) (by decide)] at v
  exact (by decide +kernel :
    (iterate (iterate (card false) 11 ^^^ (1 <<< 48)) 5).testBit 56≠true) v

end Rule30.TrackRide
