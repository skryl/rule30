import Rule30.CompassBellCrestSelectorGateCode

namespace Rule30.HiddenTile.Difference.Gate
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

theorem contact (e : Calibrated x k w) (l : Lower x k w.length a b) (h : k≤w.count true) :
    Outcome (run x (stop k w.length)) 0 (answer a b (choose k w)) :=
  decideAt (ready e l h) (signal e h)

theorem result (e : Calibrated x k w) (l : Lower x k w.length a b) (h : k≤w.count true) :
    detector.eventually x ↔ answer a b (choose k w)=true := by
  have f := contact e l h
  cases q : answer a b (choose k w) with
  | false =>
    rw [q] at f
    constructor
    · rintro ⟨t,u⟩
      by_cases d : t<stop k w.length
      · exact (before e h d u).elim
      have z := f (t-stop k w.length) (by omega)
      rw [←run_add,Nat.add_sub_of_le (by omega : stop k w.length≤t)] at z
      exact (z u).elim
    intro g;contradiction
  | true =>
    rw [q] at f
    obtain ⟨t,_,_,g⟩ := f
    rw [←run_add] at g
    exact ⟨fun _ => rfl,fun _ => ⟨_,g⟩⟩

theorem physical (a b : Bool) (k : Nat) (w : List Bool) (h : k≤w.count true) :
    let r := run ((code a b k).row w) (stop k w.length)
    r (-23)=a ∧ r (-26)=b ∧ r (-9)=choose k w := by
  rw [encoded]
  exact source (ready (upper _ _ _ _) (lower _ _ _ _) h) (signal (upper _ _ _ _) h)

theorem alarm (a b : Bool) (k : Nat) (w : List Bool) :
    detector.eventually ((code a b k).row w) ↔
      w.count true<k ∨ answer a b (choose k w)=true := by
  rw [encoded]
  have e := upper a b k w
  by_cases p : w.count true<k
  · exact ⟨fun _ => .inl p,fun _ => ⟨_,earlyHit e p⟩⟩
  rw [result e (lower _ _ _ _) (by omega),or_iff_right p]

end Rule30.HiddenTile.Difference.Gate
