import Rule30.LampStopCarrier29RailLockWave

/-! A change of a finite interval in the periodic row. The end
of the strip passes the 58-tick test at 883 and fails at 884. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

open Ruler (frame)
namespace Wave

def patch : Row := fun i =>
  if -883≤i ∧ i<0 then alternative.testBit (-1-i).toNat else row i

theorem exterior (i : Int) (h : i< -883 ∨ 0≤i) : patch i=row i :=
  if_neg (by omega)

theorem gateInput : Seen patch 0 first := by
  refine ⟨realized.bound,?_⟩
  have e : ∀j≥0,patch j=row j := fun j h => exterior j (.inr h)
  intro t
  rw [←realized.shows,port,port,Ruler.same e t _ (by omega),Ruler.same e t _ (by omega)]

theorem loaded : Word patch 0 883 alternative := by
  intro j l
  rw [patch,if_pos (by omega),show ((-1:Int)-(0-1-↑j)).toNat=j by omega]

theorem returned : Strip patch 0 883 := install enough gateInput loaded

theorem different : ¬Word patch 0 293 rail := by
  intro h
  have e := (loaded 131 (by decide)).symm.trans (h 131 (by decide))
  exact (by decide : alternative.testBit 131≠rail.testBit 131) e

def endFace : Nat → Face
  | 0 => first
  | j+1 => next (endFace j) (alternative.testBit j)

theorem endSeen (m : Nat) (l : m≤883) : Seen patch (0-↑m) (endFace m) := by
  induction m with
  | zero => simpa [endFace] using gateInput
  | succ m ih =>
    have h := returned m (by omega)
    rw [show (0:Int)-1-↑m=0-↑m-1 by omega] at h
    have f := (ih (by omega)).output h
    rw [show patch (0-↑m-1)=alternative.testBit m by
      rw [←loaded m (by omega),show (0:Int)-↑m-1=0-1-↑m by omega]] at f
    rw [show (0:Int)-↑(m+1:Nat)=0-↑m-1 by omega,endFace]
    exact f

set_option maxRecDepth 48000 in
set_option maxHeartbeats 300000000 in
theorem odd : wraps (endFace 883)=false := by decide +kernel

theorem changed : frame patch 58 (-884)≠patch (-884) := by
  have q := endSeen 883 (Nat.le_refl _)
  have a := q.predicts (Nat.le_refl 58)
  rw [show 0-↑(883:Nat)-1=(-884:Int) by decide] at a
  intro h
  rw [h] at a
  have e := (close _ _).mpr a.symm
  rw [odd] at e
  exact Bool.false_ne_true e

end Wave

end Rule30.LampStop.Carrier29.RailLock
