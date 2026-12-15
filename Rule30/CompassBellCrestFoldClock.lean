import Rule30.CompassBellCrestFoldInstall

/-!
A fixed clock for every source word. The first report lies in
the marked command, either at its opening tick or 1376 ticks
later. The same two local tests read all live marked phases.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open HiddenTile.Difference (detector)

def tick (j : Nat) :=
  41069*(j/4)+(if j%4=0 then 0 else if j%4=1 then 22644 else if j%4=2 then 24021 else 32545)
def scene (xs : Data) (j : Nat) := run (board xs) (tick j)
def signal (x : Row) := detector.fires x ∨ detector.fires (run x 1376)

variable {xs : Data} {i j t k : Nat} {b : Bool}

theorem bounded (j : Nat) : tick j+1376<tick (j+1) ∧ tick (j+1)≤tick j+22644 := by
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
    whenAt k b=tick (4*k+1)+(if b then 1376 else 0) := by
  unfold tick whenAt delay
  rw [show (4*k+1)%4=1 by omega,show (4*k+1)/4=k by omega]
  cases b <;> simp [Nat.add_assoc]

theorem next (h : Ready xs j) (m : ¬target.marked (atStep xs j)) : Ready xs (j+1) := by
  intro i l
  by_cases q : i=j
  · rw [q];exact m
  exact h _ (by omega)

theorem noEarlier (p : Ready xs j) (l : t<tick j) : ¬detector.fires (run (board xs) t) := by
  intro g
  by_cases q : Equal xs
  · exact q.quiet ⟨_,g⟩
  obtain ⟨k,b,e⟩ := complete (room xs) q 1
  have d : j≤4*k+1 := Nat.le_of_not_gt (fun z => p _ z e.first.2)
  have a := e.physical.2 t g
  rw [atEvent] at a
  rcases Nat.lt_or_eq_of_le d with u|u
  · have := strict u;omega
  rw [u] at l;omega

theorem markedHead (p : Ready xs j) (m : target.marked (atStep xs j)) :
    ∃b,Found xs 1 ((j-1)/4) b ∧ 4*((j-1)/4)+1=j := by
  have q : ¬Equal xs := fun e => e.silent _ m
  obtain ⟨k,b,e⟩ := complete (room xs) q 1
  have d : j≤4*k+1 := Nat.le_of_not_gt (fun z => p _ z e.first.2)
  have z : 4*k+1≤j := Nat.le_of_not_gt (fun l => e.first.1 _ l m)
  rw [show (j-1)/4=k by omega]
  exact ⟨b,e,by omega⟩

theorem report (p : Ready xs j) : signal (scene xs j) ↔ target.marked (atStep xs j) := by
  constructor
  · intro g
    apply Classical.byContradiction
    intro m
    have h := (bounded j).1
    rcases g with q|q
    · exact noEarlier (next p m) (by omega) q
    rw [scene,←run_add] at q
    exact noEarlier (next p m) h q
  intro m
  obtain ⟨b,e,d⟩ := markedHead p m
  have g := e.physical.1
  rw [atEvent,d,run_add] at g
  cases b
  · exact .inl g
  exact .inr g

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
