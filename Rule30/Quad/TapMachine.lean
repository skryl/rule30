import Rule30.Quad.TapWord

/-!
The stationary machine on freely chosen raw bits checks for an even
integer. While the integer is odd, one step is exactly a fixed 272-bit
extension followed by 272 right-moving updates.
-/
namespace Rule30.Quad.Tap
open Compact (alarm)

def done (a : Nat) := a.testBit 0=false

theorem cell (a : Nat) : seed a 15=a.testBit 0 := ((word a) 0).symm

theorem event (a t : Nat) (ht : t<272) :
    alarm.fires (run (seed a) t) ↔ t=19 ∧ done a := by
  rw [(prepared a).detector t ht,cell,done]

theorem step (a : Nat) (go : ¬done a) : run (seed a) 272=seed (next a) := by
  have h := prepared a
  have one : seed a 15=true := by
    rw [cell]
    cases e : a.testBit 0 with
    | false => exact (go e).elim
    | true => rfl
  exact unique (h.next one) (step_word h (word a))

def simulation : Simulation next done alarm where
  Rel a x := x=seed a
  finish := by
    rintro a _ rfl stop
    exact ⟨19,(event _ _ (by decide)).mpr ⟨rfl,stop⟩⟩
  advance := by
    rintro a _ rfl go
    exact ⟨272,by decide,step a go,fun j hj hit => go ((event a j hj).mp hit).2⟩

theorem correct (a : Nat) : Halts next done a ↔ alarm.eventually (seed a) :=
  simulation.correct rfl

end Rule30.Quad.Tap
