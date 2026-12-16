import Rule30.QueueVetoAnchor

/-! Exactly 151 eastern cells guarantee both repairs and a timely
high return. The lower bound already holds for the first pair 01. -/
namespace Rule30.QueueVeto.Hops
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink.Course
variable {x : Row} {b : Int} {w n t : Nat}

theorem prepare (h : Supply x b 151 (input true)) :
    Steps x b 2 ∧ Lower (run x 106) (b+82) 11 ∧ three.holds (run x 106) (b+82) := by
  obtain ⟨i,g,e⟩ := here h
  obtain ⟨j,o,q⟩ := there g e
  rw [←run_add,show b+41+41=b+82 by omega] at o q
  refine ⟨?_,o,q⟩
  intro k l
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · simpa using i
  simpa using j

theorem arrival (h : Supply x b 151 (input true)) (i : Nat) :
    First x (b-41*↑i) (429+129*i) ∧ Pulse (run x (429+129*i)) (b-41*↑i) := by
  obtain ⟨c,l,h⟩ := prepare h
  obtain ⟨g,f⟩ := far l h
  rw [show 429+129*i=53*2+65+129*(2+i) by omega]
  rw [show b+82=b+41*↑(2:Nat) by omega] at g f
  exact c.arrival g f i

def other := 0xf81c8393ac16e9614be5927af46e5e17e22f16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem bound : inspect (fun _ _ => true) 430 11 other=true := by decide +kernel

theorem minimum (n : Nat) :
    (∀ x d, Supply x d n (input true) → First x d 429) ↔ 151≤n := by
  constructor
  · intro g
    apply Nat.le_of_not_lt
    intro l
    have a : Has (lay 0 11 other) (0+1) 150 other := fun j _ => (upper _ _ _ _).symm
    have q : Has (lay 0 11 other) (0+1) 150 (input true) :=
      a.replace (Nat.le_refl _) (by decide +kernel)
    have m := g (lay 0 11 other) 0 ⟨lower _ _ _,fun j hj => q j (by omega)⟩
    exact ((inspected bound 0).1.1 429 (by decide)).2 m.1
  intro l x d h
  have m : Supply x d 151 (input true) := ⟨h.1,fun i k => h.2 i (by omega)⟩
  simpa using (arrival m 0).1

end Rule30.QueueVeto.Hops
