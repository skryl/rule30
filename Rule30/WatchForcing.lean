import Rule30.WatchValues

/-!
For each operation, the corresponding archive bit controls the
eventual decision. Complementing just that site at tick 300 reverses
the result in a diagnostic copy, for all four pairs of operands.
-/
namespace Rule30.Watched.Control.Store.Recall

open Gates (Op result)

private def swap_time (g : Op) (a b : Bool) : Nat :=
  let r : Nat × Nat × Nat × Nat :=
    match g.val with
    | 0 => (50, 60, 50, 50)
    | 1 => (40, 76, 46, 90)
    | 2 => (76, 460, 480, 350)
    | 3 => (170, 60, 256, 220)
    | 4 => (106, 50, 50, 136)
    | 5 => (50, 76, 490, 96)
    | 6 => (86, 50, 60, 730)
    | 7 => (110, 60, 170, 110)
    | 8 => (260, 86, 226, 180)
    | 9 => (40, 40, 100, 40)
    | 10 => (450, 50, 46, 180)
    | 11 => (120, 90, 180, 40)
    | 12 => (106, 570, 150, 40)
    | 13 => (40, 90, 50, 40)
    | 14 => (50, 90, 90, 160)
    | _ => (340, 50, 60, 40)
  if b then if a then r.2.2.2 else r.2.2.1
  else if a then r.2.1 else r.1

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
private theorem altered : ∀ g : Op, ∀ a b : Bool,
    let z := archive a b ^^^ 2^(address g-2)
    Locked z ∧ cert (word z (count g) <<< 1) (swap_time g a b) (!(result g a b))=true :=
  by unfold Locked;decide +kernel

theorem depends (g : Op) (a b : Bool) :
    alarm.eventually (flip (run (seed g a b) 300) (address g)) ↔ result g a b=false := by
  obtain ⟨p,q⟩ := altered g a b
  have z := (positions g).1
  rw [revisited,show (↑(address g):Int)=2+↑(address g-2) by omega,←bit_flip]
  change alarm.eventually (input (hold (count g) []) _) ↔ _
  rw [(loop [] (p.live _)).eventual]
  have f := checked q
  cases h : result g a b <;> rw [h] at f
  · exact ⟨fun _ => rfl,fun _ => ⟨_,f.1⟩⟩
  exact ⟨fun z => False.elim (f z),fun k => by cases k⟩

theorem read_back (g : Op) (a b : Bool) :
    let s := run (seed g a b) 300
    (alarm.eventually s ↔ s (address g)=true) ∧
    (alarm.eventually (flip s (address g)) ↔ s (address g)=false) := by
  dsimp only
  rw [(simultaneous g g a b).2,depends]
  refine ⟨?_,Iff.rfl⟩
  rw [revisited,←(saved _ _ _).2.eventual]
  exact evaluate g a b

end Rule30.Watched.Control.Store.Recall
