import Rule30.TransitPostLoad
import Rule30.TwoMachine

/-!
A physical two-counter branch inside the moving frame of a single
marker. At every valid instruction site 11 carries X positive, site
7 carries Y positive, and site 8 selects X. Fourteen ticks later
site 19 says whether the selected register is zero. The high registers
to the left of the gate are arbitrary. Each of the three input cells
can be assigned independently, including by an isolated edit.
-/
namespace Rule30.Two.Ray
open Packet Ruler Transit.Post

def word (x y s u : Bool) :=
  944 + 64*x.toNat + 4*y.toNat + 8*s.toNat + 2*u.toNat

def Gate (z : Row) (x y s : Bool) := Has z 5 29 (word x y s (z 6))

def put (z : Row) (x y s : Bool) : Row := fun j =>
  if j=11 then x else if j=7 then y else if j=8 then s else z j

def answer (z : Row) := run z 14 19

private theorem check : ∀ x y s u : Bool,
    (evolve (word x y s u) 14).testBit 0=(!(if s then x else y)) := by
  decide +kernel

private theorem rewire : ∀ x y s u a b c : Bool, ∀ i : Fin 29,
    (word a b c u).testBit i =
      (if i.val=6 then a else if i.val=2 then b else if i.val=3 then c
       else (word x y s u).testBit i) := by decide +kernel

variable {z : Row} {x y s : Bool}

theorem Gate.output (h : Gate z x y s) : answer z=(!(if s then x else y)) := by
  have e := Has.after (m:=1) h 14 (by decide) 0 (by decide)
  exact e.symm.trans (check _ _ _ _)

theorem Gate.inputs (h : Gate z x y s) : z 11=x ∧ z 7=y ∧ z 8=s := by
  have e : ∀ a b c u : Bool, (word a b c u).testBit 6=a ∧
      (word a b c u).testBit 2=b ∧ (word a b c u).testBit 3=c := by decide
  let r := e x y s (z 6)
  exact ⟨(h 6 (by decide)).symm.trans r.1,(h 2 (by decide)).symm.trans r.2.1,
    (h 3 (by decide)).symm.trans r.2.2⟩

theorem Gate.force (h : Gate z x y s) (a b c : Bool) :
    answer (put z a b c)=(!(if c then a else b)) := by
  apply Gate.output
  intro i l
  have e := rewire x y s (z 6) a b c ⟨i,l⟩
  change (word a b c (z 6)).testBit i=_
  refine e.trans ?_
  simp only [put,h i l,show (5:Int)+↑i=11 ↔ i=6 by omega,
    show (5:Int)+↑i=7 ↔ i=2 by omega,show (5:Int)+↑i=8 ↔ i=3 by omega]

theorem Gate.toggle (h : Gate z x y s) :
    ∃ w : Row, (∀ j, w j≠z j ↔ j=(if s then 11 else 7)) ∧ answer w=(!answer z) := by
  refine ⟨put z (if s then !x else x) (if s then y else !y) s,?_,?_⟩
  · intro j
    by_cases a : j=11
    · subst j;cases s <;> simp [put,h.inputs]
    by_cases b : j=7
    · subst j;cases s <;> simp [put,h.inputs]
    by_cases c : j=8
    · subst j;cases s <;> simp [put,h.inputs]
    cases s <;> simp [put,a,b,c]
  rw [h.output,h.force]
  cases s <;> rfl

end Rule30.Two.Ray
