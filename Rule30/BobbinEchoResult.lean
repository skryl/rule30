import Rule30.BobbinEchoPair

/-! One three-cell detector, three generated highs and six physical events on the same input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

theorem shared (n : Nat) (a b : Bool) :
    let q := delay n
    let t := tick 2
    let y := changeBoth q t a b
    Crossing.parse q true true 2 (actual q t) 2 (pair true true) ∧
    y (site q t 0)=(!a) ∧ y (site q t 13)=b ∧
    ((a && b)=false → reports (run y) (due q+(if a then 13 else 0)-t)) ∧
    ((a && b)=true → ∀ k,¬alarm.fires (run y k)) := by
  have e : tick 2=date 1 := timestamp 1
  have z := atDate n 1
  have f := z (index 0)
  have g := z (index 1)
  rw [relation] at f g
  have v : actual (delay n) (tick 2) (site (delay n) (tick 2) 0)=false := by
    rw [e]
    exact f.trans (by decide +kernel)
  have w : actual (delay n) (tick 2) (site (delay n) (tick 2) 13)=true := by
    rw [e]
    exact g.trans (by decide +kernel)
  dsimp only
  have d : site (delay n) (tick 2) 13<site (delay n) (tick 2) 0 := by
    rw [coordinates,coordinates];omega
  refine ⟨(Crossing.unique _ _ _ (Pin.forever 2) _ _).mpr ⟨rfl,together.symm⟩,?_,?_,
    response _ _ (by rw [e,limit];have := (symbols 1).2.2.2;omega)⟩
  · rw [changeBoth,CyclicScan.Duet.change.bit,CyclicScan.Duet.change.other _ _ _ (by omega),v]
    simp
  rw [changeBoth,CyclicScan.Duet.change.other _ _ _ (by omega),CyclicScan.Duet.change.bit,w]
  simp

theorem network (n : Nat) :
    let q := delay n
    (∀ t,¬alarm.fires (actual q t)) ∧
    (∀ j : Fin 6,actual q (date j) (loc n j)=decide (j.val<4) ∧
      reports (altered n j) (due q+lag j)) ∧
    (∀ j k : Fin 6,j.val<k.val →
      (altered n j (date k) (loc n k)≠actual q (date k) (loc n k) ↔
        j.val≠1 ∨ k.val≠2)) ∧
    (∀ k : Fin 3,∀ t,date (born k)≤t → t≤date (heard k) →
      (∀ i w,¬Crossing.parse q true true (ordinal (heard k))
        (trial q (lag (born k)) t (date (heard k))) i (true::w)) ∧
      reports (trial q (lag (born k)) t) (due q+lag (heard k))) := by
  exact ⟨Crossing.quiet _,fun j => ⟨(value _ _).trans (symbols j).2.2.1,atMilestone n j⟩,
    link n,fun k _ _ h => (relay n k h).2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
