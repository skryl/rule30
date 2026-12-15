import Rule30.DoubleTapeGappedGate
import Rule30.DoubleTapeEven
import Rule30.DoubleTapeBranchCarry

/-! A short certificate for a return above ray 183. Parity then
extends the return through the full three-bit program. -/
set_option Elab.async false

namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open Ruler

def reference (p a b c : Bool) : Row := fun j =>
  if 201≤j then stock 1928 j else if j=200 then true else
    (code p a b c).testBit (j-180).toNat

def highWord (p a : Bool) := if p then (if a then 365133 else 365129)
  else (if a then 365556 else 365552)

private def Four (w x y z u : Nat) :=
  trail w 80=x ∧ trail x 80=y ∧ trail y 80=z ∧ trail z 80=u

section
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

private theorem part000 : Four 365552 365112 365533 365057 365541 := by
  unfold Four
  decide +kernel

private theorem part001 : Four 365541 365096 365514 365077 365557 := by
  unfold Four
  decide +kernel

private theorem part002 : Four 365557 365119 365530 365061 365538 := by
  unfold Four
  decide +kernel

private theorem part003 : Four 365538 365100 365518 365075 365552 := by
  unfold Four
  decide +kernel

private theorem part010 : Four 365556 365118 365531 365060 365539 := by
  unfold Four
  decide +kernel

private theorem part011 : Four 365539 365101 365519 365074 365553 := by
  unfold Four
  decide +kernel

private theorem part012 : Four 365553 365113 365532 365056 365540 := by
  unfold Four
  decide +kernel

private theorem part013 : Four 365540 365097 365515 365076 365556 := by
  unfold Four
  decide +kernel

private theorem part100 : Four 365129 365476 365171 365466 365143 := by
  unfold Four
  decide +kernel

private theorem part101 : Four 365143 365493 365167 365454 365131 := by
  unfold Four
  decide +kernel

private theorem part102 : Four 365131 365478 365168 365464 365140 := by
  unfold Four
  decide +kernel

private theorem part103 : Four 365140 365494 365165 365452 365129 := by
  unfold Four
  decide +kernel

private theorem part110 : Four 365133 365472 365172 365468 365138 := by
  unfold Four
  decide +kernel

private theorem part111 : Four 365138 365490 365160 365451 365134 := by
  unfold Four
  decide +kernel

private theorem part112 : Four 365134 365475 365174 365471 365136 := by
  unfold Four
  decide +kernel

private theorem part113 : Four 365136 365488 365163 365448 365133 := by
  unfold Four
  decide +kernel

end

private theorem advance19 {x : Row} {w : Nat} (h : Strip x 19 w) (k : Nat) :
    Strip (frame x (101*k)) 19 (trail w k) := by
  induction k generalizing x w with
  | zero => rw [Nat.mul_zero,Ruler.origin,trail];exact h
  | succ k ih =>
    rw [show 101*(k+1)=101+101*k by omega,add,trail]
    exact ih h.chunk

private theorem Four.step {row : Row} {w x y z u : Nat} (f : Four w x y z u)
    (h : Strip row 19 w) : Strip (frame row 32320) 19 u := by
  obtain ⟨a,b,c,d⟩ := f
  have hp := advance19 h 80
  rw [a] at hp
  have hq := advance19 hp 80
  rw [b,←add] at hq
  have hr := advance19 hq 80
  rw [c,←add] at hr
  have hs := advance19 hr 80
  rw [d,←add] at hs
  exact hs

private theorem cut (p a b c : Bool) :
    Strip (shift (reference p a b c) 2) 19 (highWord p a) := by
  have check (i : Fin 19) :
      reference p a b c (182+i.val+2)=(highWord p a).testBit i.val := by
    decide +revert +kernel
  refine ⟨by cases p <;> cases a <;> decide,fun i hi => check ⟨i,hi⟩,?_⟩
  intro j hj
  rw [shift,reference,if_pos (by omega),stock,stock]
  exact bit.same (by omega)

private theorem full {x : Row} {p a : Bool} (h : Strip x 19 (highWord p a)) :
    Strip (frame x 129280) 19 (highWord p a) := by
  cases p <;> cases a <;>
    rw [show 129280=32320+32320+32320+32320 by decide,add,add,add]
  · exact part003.step (part002.step (part001.step (part000.step h)))
  · exact part013.step (part012.step (part011.step (part010.step h)))
  · exact part103.step (part102.step (part101.step (part100.step h)))
  · exact part113.step (part112.step (part111.step (part110.step h)))

theorem reference.high (p a b c : Bool) : Returns (reference p a b c) 184 129280 := by
  have h := cut p a b c
  have g := full h
  rw [move] at g
  intro j lo
  by_cases big : 203≤j
  · have e := (g.2.2 (j-2) (by omega)).trans (h.2.2 (j-2) (by omega)).symm
    rwa [shift,shift,Int.sub_add_cancel] at e
  let i := (j-184).toNat
  have e := (g.2.1 i (by unfold i;omega)).trans (h.2.1 i (by unfold i;omega)).symm
  rwa [shift,shift,show (201:Int)-↑(19:Nat)+i+2=j by unfold i;omega] at e

theorem reference.returns (p a b c : Bool) : Returns (reference p a b c) 180 (2020*512) :=
  (fourReturns (reference.high p a b c) (by decide)).twice

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
