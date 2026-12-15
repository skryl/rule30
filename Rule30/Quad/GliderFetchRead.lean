import Rule30.Quad.GliderFetchLayout

/-! One visit in absolute coordinates. The first write is used in a
NOR. It selects which member of the second pair is complemented.
The next tick reads the changed data. -/
namespace Rule30.Quad.Glider.Fetch
open Ruler
open Tally (program deck Machine)
open Branch (Block)

structure Display (x : Row) (t : Nat) (u : Int) (r : Record) : Prop where
  left : run x t (u-1457)=r.a
  right : run x t (u-1458)=r.b
  keep : run x (t+1035) (u-422)=r.a
  invert : run x (t+1035) (u-423)=(!r.b)
  result : run x (t+1102) (u-388)=r.control
  first : run x (t+3864) (u-2641)=r.c
  second : run x (t+3864) (u-2642)=r.d
  select : run x (t+3866) (u-1263)=(!r.control)
  upper : run x (t+4945) (u-1560)=(r.c ^^ (!r.control))
  lower : run x (t+4945) (u-1561)=(r.d ^^ r.control)
  answer : run x (t+4946) (u-1561)=r.value

variable {x y : Row} {t : Nat} {j u : Int} {r : Record} {p : Tally.Program}

theorem inspect (shift : Int) (h : Machine y j false (deck p)) (a : p 0=.sense r.a r.b)
    (b : p 1=.test r.c r.d) (loc : j+shift+↑t=u-78)
    (same : ∀ m : Nat,∀ i : Int,j-6429≤i → frame y m i=frame x (t+m) (i+shift)) :
    Display x t u r := by
  have f : Tally.Input y (j-2524) r.a r.b := by
    apply Tally.Input.ofPair
    · have z := h.bank.first
      rw [show deck p 0=.probe r.a r.b by change (p 0).first=_;rw [a];rfl] at z
      exact z
    rw [Int.sub_add_cancel]
    exact h.mark
  have v : Tally.Visit (frame y 3864) (j-5048) r.c r.d (!r.control) := by
    have z := h.visit (i:=1) (n:=r.control.toNat) (m:=0) (a:=r.c) (b:=r.d)
      (by rw [Tally.count,Tally.count,a,Int.zero_add];rfl) (by rw [b];rfl) (by omega)
    rwa [show (0==r.control.toNat)=(!r.control) by cases r.control <;> decide,
      show j-5048*↑(1:Nat)=j-5048 by omega] at z
  have w := (h.visit (i:=0) (n:=0) (m:=0) (a:=r.a) (b:=r.b)
    (by rfl) (by rw [a];rfl) (by omega)).original
  have take {d : Nat} {k i : Int} {v : Bool} (p : frame y d k=v)
      (lo : j-6429≤k) (site : k+shift+↑(t+d:Nat)=i) : run x (t+d) i=v := by
    rwa [same _ _ lo,frame,site] at p
  have s := v.zero.1
  have z := v.writes.upper
  have l := v.writes.lower
  have g := v.reads
  rw [←add] at s z l g
  rw [Bool.not_not] at l
  exact ⟨take w.1 (by omega) (by omega),take w.2 (by omega) (by omega),
    take f.held.1 (by omega) (by omega),take f.held.2 (by omega) (by omega),
    take f.answer (by omega) (by omega),take v.original.1 (by omega) (by omega),
    take v.original.2 (by omega) (by omega),take s (by omega) (by omega),
    take z (by omega) (by omega),take l (by omega) (by omega),take g (by omega) (by omega)⟩

theorem display {w : Block} {i : Nat} (h : Position w i r)
    (loc : Threshold.source w.length-5048*↑i+↑(Tally.elapsed (program w) i)=u-78) :
    Display (Threshold.seed w) (Tally.elapsed (program w) i) u r := by
  have z := ((Threshold.machine w).run i).ready
  apply inspect 0 z (by rw [Tally.tail,Nat.add_zero,h.head]) h.next (by omega)
  intro d k e
  rw [Int.add_zero,←add,Threshold.high w _ _ (by have := Threshold.endSlot w.length;have := h.room;omega)]

end Rule30.Quad.Glider.Fetch
