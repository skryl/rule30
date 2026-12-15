import Rule30.CompassBellCrestLoomInstall

/-!
All eight-command groups take 41069 ticks. Phase 5 is the only
phase with a possible first alarm. Both disagreement directions
fall inside that phase, with sixteen final ticks of margin for
the separate single-cell diagnostic.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)
open HiddenTile.Difference (detector firstAt)

def tick (j : Nat) :=
  41069*(j/8)+(if j%8<5 then 4500*(j%8) else if j%8=5 then 22644
    else 24021+8524*(j%8-6))

def scene (w : Word) (j : Nat) := run (board w) (tick j)

variable {w : Word} {i j t k : Nat} {b : Bool}

theorem bounded (j : Nat) : tick j+1376<tick (j+1) ∧ tick (j+1)≤tick j+8524 := by
  unfold tick
  repeat' first | split | omega

theorem strict (l : i<j) : tick i+1376<tick j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have z := (bounded j).1
    rcases Nat.lt_or_eq_of_le (show i≤j by omega) with q|q
    · have := ih q;omega
    rw [q];exact z

theorem atEvent (k : Nat) (b : Bool) :
    whenAt k b=tick (8*k+5)+(if b then 1376 else 0) := by
  unfold tick whenAt delay
  rw [show (8*k+5)%8=5 by omega,show (8*k+5)/8=k by omega]
  cases b <;> simp [Nat.add_assoc]

theorem next (p : Before w j) (m : ¬target.marked (state w j)) : Before w (j+1) := by
  intro i l
  by_cases q : i=j
  · rw [q];exact m
  exact p _ (by omega)

theorem noEarlier (e : Valid w) (p : Before w j) (l : t<tick j) :
    ¬detector.fires (run (board w) t) := by
  intro g
  rcases e.outcome with ⟨_,q⟩|⟨k,b,f,a⟩
  · exact q ⟨_,g⟩
  have d : j≤8*k+5 := Nat.le_of_not_gt (fun z => p _ z f.2)
  have z := a.2 t g
  rw [atEvent] at z
  rcases Nat.lt_or_eq_of_le d with u|u
  · have := strict u;omega
  rw [u] at l;omega

theorem command (e : Valid w) (p : Before w j) (m : target.marked (state w j)) :
    ∃b : Bool,firstAt (board w) (tick j+(if b then 1376 else 0)) := by
  rcases e.outcome with ⟨g,_⟩|⟨k,b,f,a⟩
  · exact False.elim (g.silent _ m)
  have d : j≤8*k+5 := Nat.le_of_not_gt (fun z => p _ z f.2)
  have z : 8*k+5≤j := Nat.le_of_not_gt (fun l => f.1 _ l m)
  rw [atEvent,show 8*k+5=j by omega] at a
  exact ⟨_,a⟩

theorem report (e : Valid w) (p : Before w j) :
    signal (scene w j) ↔ target.marked (state w j) := by
  constructor
  · intro g
    apply Classical.byContradiction
    intro m
    have h := (bounded j).1
    rcases g with q|q
    · exact noEarlier e (next p m) (by omega) q
    rw [scene,←run_add] at q
    exact noEarlier e (next p m) h q
  intro m
  obtain ⟨b,d⟩ := command e p m
  have g := d.1
  rw [run_add] at g
  cases b
  · exact .inl g
  exact .inr g

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
