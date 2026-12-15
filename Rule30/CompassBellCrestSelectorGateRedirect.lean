import Rule30.CompassBellCrestSelectorGateChange

namespace Rule30.HiddenTile.Difference.Gate
open Pace (seam)

variable {x : Row} {s : Bool} {k n v : Nat} {w : List Bool}

theorem revised_sound (h : Ready x false true) (p : Strip x (-14) k v)
    (l : revised s n k v=true) : Outcome x 0 (!s) := by
  induction n generalizing k v with
  | zero => exact probe_sound h.1 (start h p) rfl l
  | succ n ih =>
    rw [revised,Bool.or_eq_true,Bool.and_eq_true] at l
    rcases l with g|⟨g,r⟩
    · exact probe_sound h.1 (start h p) rfl g
    exact p.branch.elim (fun z => ih z g) (fun z => ih z r)

theorem stable {a b : Bool} (h : Ready x a b) : Ready (flip x) a b := by
  constructor
  · intro i hi
    rw [flip,if_neg (by omega)]
    exact h.1 _ hi
  intro i hi
  rw [flip,if_neg (by omega)]
  exact h.2 _ hi

theorem change (p : Strip x (-14) k v) : Strip (flip x) (-14) k (v ^^^ 32) := by
  intro i hi
  rw [flip,p _ hi,Nat.testBit_xor,show (32:Nat)=2^5 by decide,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem changed (h : Ready x false true) (l : Signal x s) :
    Outcome (flip x) 0 (!s) := by
  cases s with
  | false =>
    obtain ⟨i,hi,g⟩ := l
    exact revised_sound (stable h) (change g) (restored ⟨i,hi⟩)
  | true => exact revised_sound (stable h) (change l) moved

theorem redirect (h : k≤w.count true) :
    let y := run ((code false true k).row w) (stop k w.length)
    Outcome y 0 (choose k w) ∧ Outcome (flip y) 0 (!choose k w) := by
  rw [encoded]
  have e := upper false true k w
  have p := ready e (lower _ _ _ _) h
  have q := signal e h
  have f := decideAt p q
  rw [show answer false true (choose k w)=choose k w by cases choose k w <;> rfl] at f
  exact ⟨f,changed p q⟩

end Rule30.HiddenTile.Difference.Gate
