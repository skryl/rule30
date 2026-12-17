import Rule30.BobbinCrossingLayout

/-! The phase-four western receiver uses the same orbit as the growing queue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Crossing
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Pin (rate top pattern header input live elapsed time returnDate)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {w : Word} {a b : Bool} {i j k m n p r s t : Nat}

theorem stagePad : stage true true=pad := by
  funext i
  by_cases h : i<pin
  · rw [stage,if_pos h]
  rw [stage,if_neg h]
  exact (Copper.upper _ _ _ _ _ (by omega : pin≤i)).symm

theorem lower : Lower (run (load n true true) (due n)) (base n) 4 := by
  intro i
  rw [show base n-↑i=pin-↑i+↑(due n) by unfold base;omega]
  change frame (load n true true) (due n) (pin-↑i)=_
  cases i with
  | zero =>
    simpa only [Int.natCast_zero,Int.sub_zero,Int.add_zero] using
      ((atDue n true true 0).trans (output true true).1)
  | succ i =>
    rw [due,Ruler.add,prepared,stagePad,pad,Copper.lower _ _ _ _ _ (by omega)]
    rw [show (pin-(pin-↑(i+1:Nat))).toNat=i+1 by omega]

theorem common (n : Nat) (a b : Bool) :
    Lower (run (load n a b) (due n)) (base n-369) 0 := by
  have h : Lower (run (load n true true) (due n)) (base n-369) 0 := by
    have z := (lower (n:=n)).west.west.west.west.west.west.west.west.west
    rw [show base n-41-41-41-41-41-41-41-41-41=base n-369 by omega] at z
    exact z.phase (by decide)
  intro i
  rw [←h,show base n-369-↑i=pin-369-↑i+↑(due n) by unfold base;omega]
  change frame (load n a b) (due n) _=frame (load n true true) (due n) _
  rw [due,Ruler.add,Ruler.add,frame,frame]
  apply light_cone
  intro j _ e
  exact twoSites n a b j (by omega) (by omega)

theorem west (n : Nat) (a b : Bool) : Lower (load n a b) (floor n) 0 :=
  Copper.rewound (common n a b)

theorem silent : Locked (run (load n true true) (due n)) (base n) 4 := by
  refine ⟨lower,619,by decide,?_⟩
  intro j h
  rw [show base n+1+↑j=pin+↑(1+j:Nat)+↑(due n) by unfold base;omega]
  exact ((atDue n true true (1+j)).trans (packet ⟨j,h⟩)).symm

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
