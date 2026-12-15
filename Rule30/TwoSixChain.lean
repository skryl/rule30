import Rule30.TwoSixCellRead
import Rule30.DoubleTapeCascadeLoad

/-!
One decision can select an arbitrary number of output bits. In
the right-moving frame each sixteen-site block returns the incoming
choice and its guard, and emits the selected bit four sites behind.
The two data inputs use disjoint masks. Neither sees the choice in
advance. Material above the guard is arbitrary.
-/
namespace Rule30.Two.Six.Chain
open Ruler Rotor Rotor.Front Rotor.Front.Pair.Compass Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped

abbrev Pair := Bool × Bool
abbrev Bus := Nat → Pair

def pick (p : Pair) (b : Bool) := if b then p.1 else p.2

def word (p : Pair) :=
  31505 ^^^ (if p.1 then 290 else 0) ^^^ (if p.2 then 27784 else 0)

def Block (x : Row) (j : Int) (p : Pair) := Fits x j 16 (word p) ∧ x (j+17)=true

private theorem input (p : Pair) :
    word p<2^16 ∧ (word p).testBit 1=p.1 ∧ (word p).testBit 3=p.2 := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide

theorem disjoint : (290:Nat) &&& 27784=0 := by decide

private theorem table (p : Pair) (b : Bool) (v : Fin 8) :
    let s := word p ||| (((b.toNat+2) ||| (v.val <<< 2)) <<< 16)
    let z := (Band.mk 21 s).after 8
    4<z.width ∧ z.word.testBit 4=pick p b ∧ z.word.testBit 0=b ∧ z.word.testBit 1=true := by
  rcases p with ⟨a,c⟩
  decide +revert +kernel

variable {x : Row} {j : Int} {p : Pair}

theorem Block.data (h : Block x j p) : x (j+1)=p.1 ∧ x (j+3)=p.2 :=
  ⟨(h.1 1 (by decide)).trans (input p).2.1,(h.1 3 (by decide)).trans (input p).2.2⟩

theorem Block.run (h : Block x j p) :
    let y := frame x 8
    y (j+4)=pick p (x (j+16)) ∧ y j=x (j+16) ∧ y (j+1)=true := by
  let b := x (j+16)
  have head : Fits x (j+↑(16:Nat)) 2 (b.toNat+2) := by
    intro i l
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero]
      change b=(b.toNat+2).testBit 0
      cases b <;> decide
    rw [show j+↑(16:Nat)+↑(1:Nat)=j+17 by omega,h.2]
    cases b <;> decide
  let empty : Class := ⟨0,1,0⟩
  have g : Guard empty x (j+↑(16:Nat)+↑(2:Nat)) :=
    ⟨0,by decide,fun i l => False.elim (Nat.not_lt_zero i l)⟩
  obtain ⟨v,f⟩ := g.extend 3
  have e : empty.extend v.val=v.val := by simp [empty,Class.extend,Class.word,mask]
  rw [e] at f
  let s := word p ||| (((b.toNat+2) ||| (v.val <<< 2)) <<< 16)
  have z : (Band.mk 21 s).Has x j :=
    h.1.join (head.join f (by cases b <;> decide)) (input p).1
  obtain ⟨l,a,c,d⟩ := table p b v
  have k := z.run 8
  refine ⟨(k 4 l).trans a,?_,(k 1 (Nat.lt_trans (by decide) l)).trans d⟩
  have u := (k 0 (Nat.lt_trans (by decide) l)).trans c
  simpa only [Int.natCast_zero,Int.add_zero] using u

end Rule30.Two.Six.Chain
