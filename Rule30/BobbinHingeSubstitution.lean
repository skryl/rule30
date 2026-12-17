import Rule30.BobbinHingeCycle

/-! A phase-two counter computes both next bits under arbitrary replacement of its two operands. The suffix can be any word, including a program that changes the entry phase of the following sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear
open Fifo.Gear.Ring (Pair)
open Fifo.Gear.Counter (low high inc cell replace)

private theorem shorten {w : Word} {p : Fifo.Digit} {j : Nat} (h : j<w.length)
    (s : p+phase j=2) (b : Bool) :
    (Counter.output p w).length≤(Counter.output p (w.set j b)).length+5 := by
  obtain ⟨v,u,_,f,g⟩ := Counter.edit (List.getElem?_eq_getElem h) s b
  rw [f,g,List.length_append,List.length_append,List.length_append,List.length_append]
  have t (a : Bool) : ((if a then X else []) : Word).length≤5 := by cases a <;> decide
  have := t w[j]
  omega

theorem long (i : Index) (c d : Pair) :
    high (i+1)<(Counter.output (phi i) (replace (cell i false c) i [] d)).length := by
  let w := cell i false c
  have l : w.length=12765 := Counter.cellLength _ _ _
  obtain ⟨_,a,b,g,f⟩ := Counter.dates i
  have h := shorten (show high i<w.length by omega) f d.1
  have e := shorten (show low i<(w.set (high i) d.1).length by rw [List.length_set];omega) g d.2
  have y : Counter.output (phi i) w=cell (i+1) false c := (Counter.changes i false c).next
  rw [y,Counter.cellLength,show Counter.size false=12765 from rfl] at h
  have := (Counter.dates (i+1)).2.2.1
  rw [replace,show Counter.work []=0 from rfl,Nat.zero_add,Nat.zero_add]
  change high (i+1)<(Counter.output (phi i) ((w.set (high i) d.1).set (low i) d.2)).length
  omega

private theorem leftSample (i : Index) (c d : Pair) (v : Word)
    (j : Nat) (h : j≤high (i+1)) :
    (Counter.output (phi i) (replace (cell i false c++v) i [] d))[j]?=
    (Counter.output (phi i) (replace (cell i false c) i [] d))[j]? := by
  have e := Nat.lt_of_le_of_lt h (long i c d)
  have a := Counter.dates i
  have f : (cell i false c).length=12765 := Counter.cellLength _ _ _
  have r : replace (cell i false c++v) i [] d=replace (cell i false c) i [] d++v := by
    simp only [replace,show Counter.work []=0 from rfl,Nat.zero_add]
    rw [List.set_append_left _ _ (show high i<(cell i false c).length by omega),
      List.set_append_left _ _ (show low i<((cell i false c).set (high i) d.1).length by rw [List.length_set];omega)]
  rw [r,Counter.output,Fifo.scan.append]
  change (Fifo.children ((scan (phi i) _).ones++_))[j]?=_
  rw [Fifo.children,List.flatMap_append]
  exact List.getElem?_append_left e

theorem localCarry (i : Index) (c d : Pair) (v : Word) :
    let y := Counter.output (phi i) (replace (cell i false c++v) i [] d)
    y[low (i+1)]?=some (inc d).2 ∧ y[high (i+1)]?=some (inc d).1 := by
  have a := Counter.response i [] [] c d
  have r : Counter.page i ([]++[c])=cell i false c++trailer i := by
    simp only [Counter.page, Counter.body,List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have f : low (i+1)≤high (i+1) := by have := Counter.dates (i+1);omega
  dsimp only at a ⊢
  rw [r,show Counter.work []=0 from rfl,Nat.zero_add,Nat.zero_add] at a
  rw [leftSample _ _ _ _ _ f,leftSample _ _ _ _ _ (Nat.le_refl _)] at a ⊢
  exact a


end Rule30.ForwardLoom.Bobbin.Hinge
