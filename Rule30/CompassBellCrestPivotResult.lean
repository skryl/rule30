import Rule30.CompassBellCrestPivotCode

namespace Rule30.HiddenTile.Difference.Pivot
open Ruler (frame)

def choose (k : Nat) (w : List Bool) := decide (k<w.count true)

variable {x : Row} {k : Nat} {w : List Bool} {a b : Bool}

theorem signal (e : Calibrated x k w) (h : k≤w.count true) :
    Signal (run x (stop k w.length)) (choose k w) := by
  have shift (i : Nat) :
      (-14:Int)+↑i=gate k w.length+↑i+↑(stop k w.length) := by unfold gate;omega
  by_cases p : k<w.count true
  · rw [choose,decide_eq_true p]
    intro i hi
    rw [shift]
    exact overshoot e p i hi
  rw [choose,decide_eq_false p]
  obtain ⟨j,l,f⟩ := exactTime e (by omega)
  refine ⟨j,l,?_⟩
  intro i hi
  rw [shift]
  exact f _ hi

theorem physical (a b : Bool) (k : Nat) (w : List Bool) (h : k≤w.count true) :
    let r := run ((code a b k).row w) (stop k w.length)
    r (-28)=(!a) ∧ r (-21)=b ∧ r (-9)=choose k w := by
  rw [encoded]
  exact source (ready (upper _ _ _ _) (lower _ _ _ _) h) (signal (upper _ _ _ _) h)

theorem diagnostic (a b : Bool) (k : Nat) (w : List Bool) (h : k≤w.count true)
    (l r f : Bool) :
    let y := run ((code a b k).row w) (stop k w.length)
    Outcome (change y l r f) 0 (answer (a ^^ l) (b ^^ r) (choose k w ^^ f))
      (due (a ^^ l) (b ^^ r) (choose k w) f) := by
  rw [encoded]
  exact control (ready (upper _ _ _ _) (lower _ _ _ _) h) (signal (upper _ _ _ _) h) l r f

theorem all (a b : Bool) (k : Nat) (w : List Bool) (h : k≤w.count true) :
    Outcome ((code a b k).row w) 0 (answer a b (choose k w))
      (stop k w.length+due a b (choose k w) false) := by
  have z := diagnostic a b k w h false false false
  simp only [same,Bool.xor_false,Outcome,Nat.zero_add,←run_add] at z
  rw [Outcome,Nat.zero_add]
  constructor
  · intro i _ lt
    by_cases p : i<stop k w.length
    · rw [encoded];exact before (upper _ _ _ _) h p
    have g := z.1 (i-stop k w.length) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : stop k w.length≤i)] at g
  split
  next g =>
    rw [if_pos g] at z
    exact z.2
  next g =>
    rw [if_neg g] at z
    intro i l
    have q := z.2 (i-stop k w.length) (by omega)
    rwa [Nat.add_sub_of_le (by omega : stop k w.length≤i)] at q

theorem outcome {n : Nat} (z : Outcome x 0 b n) :
    detector.eventually x ↔ b=true := by
  cases b with
  | true =>
    have h : detector.fires (run x (0+n)) := z.2
    exact ⟨fun _ => rfl,fun _ => ⟨_,h⟩⟩
  | false =>
    have h : ∀i,0+n≤i → ¬detector.fires (run x i) := z.2
    constructor
    · rintro ⟨i,e⟩
      by_cases f : i<n
      · exact (z.1 i (by omega) (by omega) e).elim
      exact (h i (by omega) e).elim
    intro e;contradiction

theorem alarm (a b : Bool) (k : Nat) (w : List Bool) (h : k≤w.count true) :
    detector.eventually ((code a b k).row w) ↔ answer a b (choose k w)=true :=
  outcome (all _ _ _ _ h)

end Rule30.HiddenTile.Difference.Pivot
