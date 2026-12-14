import Rule30.CompassFourSignedEncoding

/-!
A fixed stationary test of an arbitrary half-line adjoining
the returning four-bit controller. Any initial difference from
the reference rail eventually reaches this reader. Its first
report gives the exact leading distance outside the window.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed.Screen
open Ruler
open Counter (key)

def pattern (x : Row) (t : Nat) :=
  ∀ i : Nat, i<10 → x (-1-i)=Quick.Decade.ground t i

/-- A predicate of just the nineteen physical sites −10..8. -/
def valid (x : Row) :=
  (∃ t : Fin 10, pattern x t.val) ∧ (alarm.fires x → pattern x 0)

def reports (x : Row) := ∃ t, ¬valid (run x t)
def First (x : Row) (t : Nat) := ¬valid (run x t) ∧ ∀ u<t, valid (run x u)

def time (j : Int) := (-10-j).toNat

theorem locality {x y : Row} (h : ∀ j, -10≤j → j≤8 → x j=y j) :
    valid x ↔ valid y := by
  have a (t : Nat) : pattern x t ↔ pattern y t := by
    constructor
    · intro p i hi
      rw [← h _ (by omega) (by omega), p _ hi]
    intro p i hi
    rw [h _ (by omega) (by omega), p _ hi]
  have b : alarm.fires x ↔ alarm.fires y := by
    rw [alarm.iff,alarm.iff]
    constructor
    · intro p i hi
      rw [← h _ (by omega) (by omega),p i hi]
    intro p i hi
    rw [h _ (by omega) (by omega),p i hi]
  simp only [valid,a,b]

theorem silent (t : Nat) : valid (run base t) := by
  constructor
  · refine ⟨⟨t%10,by omega⟩,?_⟩
    intro i _
    rw [stable]
    simp only [Quick.Decade.ground,Quick.Decade.field,Nat.mod_mod]
  intro h i _
  rw [stable,(event _).mp h]

private theorem predicted :
    ∀ u t : Fin 10,
      (∀ i : Fin 9, Quick.Decade.ground u.val i.val=Quick.Decade.ground t.val i.val) →
      Quick.Decade.ground u.val 9=Quick.Decade.ground t.val 9 := by decide +kernel

theorem incoming {x y : Row} (e : Rightmost x y (-10)) (v : valid y) : ¬valid x := by
  intro u
  obtain ⟨i,hi⟩ := u.1
  obtain ⟨j,hj⟩ := v.1
  have equal : ∀ a : Fin 9, Quick.Decade.ground i.val a.val=Quick.Decade.ground j.val a.val := by
    intro a
    rw [← hi _ (by omega),← hj _ (by omega)]
    exact e.2 _ (by omega)
  exact e.1 (((hi 9 (by decide)).trans (predicted i j equal)).trans (hj 9 (by decide)).symm)

theorem initial {x : Row} {j : Int} (e : Rightmost x base j) (neg : j<0)
    (near : -10≤j) : ¬valid x := by
  intro h
  have a : alarm.fires x := by
    rw [alarm.iff]
    intro i hi
    rw [e.2 _ (by omega)]
    exact (alarm.iff _).mp alarm.now i hi
  have g := h.2 a (-1-j).toNat (by omega)
  have b := base.west (-1-j).toNat
  rw [show (-1:Int)-↑(-1-j).toNat=j by omega] at g b
  exact e.1 (g.trans b.symm)

theorem first {x : Row} {j : Int} (e : Rightmost x base j) (neg : j<0) :
    First x (time j) := by
  constructor
  · by_cases h : -10≤j
    · rw [time,show ((-10:Int)-j).toNat=0 by omega,run]
      exact initial e neg h
    have a := e.after (time j)
    rw [show j+↑(time j)= -10 by unfold time;omega] at a
    exact incoming a (silent _)
  intro t ht
  apply (locality (x:=run x t) (y:=run base t) ?_).mpr (silent t)
  intro k lo _
  exact (e.after t).2 _ (by unfold time at ht;omega)

theorem ready.agree {x : Row} (h : Ready x key start) :
    ∀ j≥0, x j=base j := by
  intro j hj
  simpa only [Int.toNat_of_nonneg hj] using (h j.toNat).trans (Signed.ready j.toNat).symm

/-- Passing through tick t tests all cells to the right of, and
including, ray −10−t. The unseen tape can be arbitrary. -/
theorem through {x : Row} (h : Ready x key start) (t : Nat) :
    (∀ u≤t, valid (run x u)) ↔ ∀ j≥ -10-(t:Int), x j=base j := by
  have same := ready.agree h
  constructor
  · intro p j hj
    by_cases q : x=base
    · exact congrFun q _
    obtain ⟨k,e⟩ := exists_rightmost (r:=-1) q (fun i hi => same _ (by omega))
    have neg : k<0 := Int.lt_of_not_ge fun a => e.1 (same _ a)
    by_cases gt : k<j
    · exact e.2 _ gt
    exact False.elim ((first e neg).1 (p _ (by unfold time;omega)))
  intro g u hu
  apply (locality (x:=run x u) (y:=run base u) ?_).mpr (silent u)
  intro j lo _
  exact light_cone (fun k l _ => g k (by omega))

theorem detects {x : Row} (h : Ready x key start) : reports x ↔ x≠base := by
  constructor
  · rintro ⟨t,a⟩ rfl
    exact a (silent t)
  intro p
  have g := ready.agree h
  obtain ⟨k,e⟩ := exists_rightmost (r:=-1) p (fun i hi => g _ (by omega))
  have neg : k<0 := Int.lt_of_not_ge fun a => e.1 (g _ a)
  exact ⟨_,(first e neg).1⟩

theorem reset {x : Row} (h : Ready x key start) (n : Nat) :
    Ready (frame x (8192*n)) key start := by
  induction n with
  | zero => rw [Nat.mul_zero,origin];exact h
  | succ n ih =>
    rw [Nat.mul_succ,add]
    have a := ih.forever 16
    rw [period] at a
    exact a

theorem repeated {x : Row} (h : Ready x key start) (n : Nat) :
    reports (frame x (8192*n)) ↔ frame x (8192*n)≠base :=
  detects (reset h n)

end Rule30.Rotor.Front.Pair.Compass.Four.Signed.Screen
