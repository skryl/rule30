import Rule30.DoubleTapeBand

/-! One digit of an arbitrary-length borrow chain. The same sixteen
cells work for all four values. The trigger is the next raw cell.
Eight ticks later a borrow and a fixed guard are in place at the
lower end, regardless of all other cells above the trigger pair. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler Gapped

abbrev Digit := Fin 4

def word (d : Digit) := 4882+64*(d.val%2)+8*(d.val/2)

def digit (x : Row) (j : Int) := (x (j+6)).toNat+2*(x (j+3)).toNat

def Stage (x : Row) (j : Int) (d : Digit) :=
  Fits x j 16 (word d) ∧ x (j+17)=true

def borrow (d : Digit) (q : Bool) := q && decide (d.val=0)
def minus (d : Digit) (q : Bool) := (d.val+if q then 3 else 0)%4

variable {x : Row} {j : Int} {d : Digit}

private theorem shown (d : Digit) :
    let w := word d
    w<2^16 ∧ (w.testBit 6).toNat+2*(w.testBit 3).toNat=d.val ∧ w.testBit 0=false := by
  decide +revert +kernel

private theorem table (d : Digit) (q : Bool) (v : Fin 32) :
    let w := word d ||| (((q.toNat+2) ||| (v.val <<< 2)) <<< 16)
    let y := (Band.mk 23 w).after 8
    6<y.width ∧ (y.word.testBit 6).toNat+2*(y.word.testBit 3).toNat=minus d q ∧
      y.word.testBit 0=borrow d q ∧ y.word.testBit 1=true := by
  decide +revert +kernel

private theorem upper (x : Row) (j : Int) : ∃ v : Fin 32, Fits x j 5 v.val := by
  let empty : Class := ⟨0,1,0⟩
  have g : Guard empty x j := ⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  obtain ⟨v,fit⟩ := g.extend 5
  have eq : empty.extend v.val=v.val := by simp [empty,Class.extend,Class.word,mask]
  rw [eq] at fit
  exact ⟨v,fit⟩

theorem Stage.open (s : Stage x j d) : digit x j=d.val ∧ x j=false := by
  obtain ⟨_,a,b⟩ := shown d
  constructor
  · change (x (j+↑(6:Nat))).toNat+2*(x (j+↑(3:Nat))).toNat=_
    rw [s.1 6 (by decide),s.1 3 (by decide)]
    exact a
  simpa only [Int.natCast_zero,Int.add_zero] using (s.1 0 (by decide)).trans b

theorem Stage.run (s : Stage x j d) :
    let q := x (j+16)
    digit (frame x 8) j=minus d q ∧ frame x 8 j=borrow d q ∧ frame x 8 (j+1)=true := by
  let q := x (j+16)
  have head : Fits x (j+↑(16:Nat)) 2 (q.toNat+2) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero]
      change q=(q.toNat+2).testBit 0
      cases q <;> decide
    rw [show j+↑(16:Nat)+↑(1:Nat)=j+17 by omega,s.2]
    cases q <;> decide
  obtain ⟨v,f⟩ := upper x (j+↑(16:Nat)+↑(2:Nat))
  let w := word d ||| (((q.toNat+2) ||| (v.val <<< 2)) <<< 16)
  have obs : (Band.mk 23 w).Has x j :=
    s.1.join (head.join f (by cases q <;> decide)) (shown d).1
  obtain ⟨bound,e,u,r⟩ := table d q v
  have y := obs.run 8
  refine ⟨?_,?_,?_⟩
  · change (frame x 8 (j+↑(6:Nat))).toNat+2*(frame x 8 (j+↑(3:Nat))).toNat=_
    rw [y 6 bound,y 3 (Nat.lt_trans (by decide) bound)]
    exact e
  · have z := (y 0 (Nat.lt_trans (by decide) bound)).trans u
    simpa only [Int.natCast_zero,Int.add_zero] using z
  exact (y 1 (Nat.lt_trans (by decide) bound)).trans r

theorem Stage.balance (s : Stage x j d) :
    digit (frame x 8) j+(x (j+16)).toNat=d.val+4*(frame x 8 j).toNat := by
  rw [s.run.1,s.run.2.1]
  exact (show ∀ (d : Digit) (q : Bool),
    minus d q+q.toNat=d.val+4*(borrow d q).toNat by decide) d _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
