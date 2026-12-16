import Rule30.ForwardLoomBraidBell110BobbinDelay

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

theorem sameStart (n m : Nat) (i : Int) (g : i<extent m) :
    origin n (dead m) i=origin n (liveTape m) i := by
  by_cases u : i<0
  · exact shared _ _ _ _ u
  rw [fieldAt _ _ _ (by omega),fieldAt _ _ _ (by omega)]
  have z := common m i.toNat (by omega)
  rwa [show (↑i.toNat:Int)=i by omega] at z

theorem sameBefore (n m t : Nat) (i : Int) (g : i+↑t<extent m) :
    run (origin n (dead m)) t i=run (origin n (liveTape m)) t i := by
  apply light_cone
  intro j _ a
  exact sameStart _ _ _ (by omega)

theorem lower (d : Detector) (n : Nat)
    (sound : ∀w,d.eventually (origin n w) → drains w) (m t : Nat)
    (g : d.fires (run (origin n (dead m)) t)) :
    extent m≤d.start+↑d.pattern.length-1+↑t := by
  apply Int.le_of_not_gt
  intro u
  apply (status m).2
  apply sound
  refine ⟨t,?_⟩
  intro i
  rw [←sameBefore _ _ _ _ (by omega)]
  exact g i

theorem sameGate (n m j : Nat) (u : j≤n)
    (l : ↑(East.period*n:Nat)+10065<extent m) :
    East.probe (East.board (encoded (dead m))) j=
      East.probe (East.board (encoded (liveTape m))) j := by
  have p := Nat.mul_le_mul_left East.period u
  rw [←Link.Ladder.sample n _ u,←Link.Ladder.sample n _ u,East.physical,East.physical]
  change (if run (origin n (dead m)) (East.period*j+10055) 9 then
      run (origin n (dead m)) (East.period*j+10055) 8 else
      run (origin n (dead m)) (East.period*j+10055) 10)=_
  rw [sameBefore _ _ _ _ (by omega),sameBefore _ _ _ _ (by omega),
    sameBefore _ _ _ _ (by omega)]
  rfl

theorem sameAlarm (n m : Nat) (l : ↑(East.period*n:Nat)+10065<extent m) :
    (∃t,alarm (origin n (dead m)) t) ↔ (∃t,alarm (origin n (liveTape m)) t) := by
  rw [gate,gate]
  apply exists_congr
  intro j
  by_cases u : j≤n
  · rw [sameGate _ _ _ u l]
  simp [u]

/-- Every fixed finite ladder on the compiled data either misses an
exhaustion or gives a false positive. Both example words have the
same number of bits before and after compilation. -/
theorem noFiniteCutoff (n : Nat) :
    ¬∀w,(∃t,alarm (origin n w) t) ↔ drains w := by
  let m := 404*(n+1)
  have q := sameAlarm n m (by unfold extent East.period m;omega)
  intro h
  exact (status m).2 ((h _).mp (q.mp ((h _).mpr (status m).1)))

end Rule30.ForwardLoom.Bobbin.Port
