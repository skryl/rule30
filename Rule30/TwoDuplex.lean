import Rule30.DoubleTapeCascadeLoad
import Rule30.TwoMachine

/-!
One raw cell chooses a successor state *and* an independent output.
All sixteen transition tables have the same geometry. The four entries
are visible at the same input positions for every table. The next
base-four borrow digit may follow without any conversion of the state.
-/
namespace Rule30.Two.Duplex
open Ruler Rotor Rotor.Front Rotor.Front.Pair.Compass Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped

structure Gate where
  next0 : Bool
  next1 : Bool
  emit0 : Bool
  emit1 : Bool
  deriving DecidableEq, Repr

def Gate.next (g : Gate) (b : Bool) := if b then g.next1 else g.next0
def Gate.emit (g : Gate) (b : Bool) := if b then g.emit1 else g.emit0

def Gate.word (g : Gate) : Nat :=
  [352,1809,98,107,316,31277,1590,55,136,6025,25746,163,708,5853,6126,719][
    g.next0.toNat+2*g.next1.toNat+4*g.emit0.toNat+8*g.emit1.toNat]?.getD 0

private theorem ports (g : Gate) :
    g.word<2^16 ∧ g.word.testBit 0=g.next0 ∧ g.word.testBit 1=g.next1 ∧
    g.word.testBit 2=g.emit0 ∧ g.word.testBit 7=g.emit1 := by
  rcases g with ⟨a,b,c,d⟩
  decide +revert +kernel

private theorem table (g : Gate) (b : Bool) (v : Fin 8) :
    let s := g.word ||| (((b.toNat+2) ||| (v.val <<< 2)) <<< 16)
    let z := (Band.mk 21 s).after 8
    4<z.width ∧ z.word.testBit 4=g.emit b ∧ z.word.testBit 0=g.next b ∧
      z.word.testBit 1=true := by
  rcases g with ⟨a,c,d,e⟩
  decide +revert +kernel

def At (x : Row) (j : Int) (g : Gate) := Fits x (j-16) 16 g.word ∧ x (j+1)=true

variable {x : Row} {j : Int} {g : Gate}

theorem At.raw (h : At x j g) :
    x (j-16)=g.next0 ∧ x (j-15)=g.next1 ∧ x (j-14)=g.emit0 ∧ x (j-9)=g.emit1 := by
  obtain ⟨_,a,b,c,d⟩ := ports g
  exact ⟨by simpa using (h.1 0 (by decide)).trans a,
    by rw [show j-15=j-16+↑(1:Nat) by omega];exact (h.1 1 (by decide)).trans b,
    by rw [show j-14=j-16+↑(2:Nat) by omega];exact (h.1 2 (by decide)).trans c,
    by rw [show j-9=j-16+↑(7:Nat) by omega];exact (h.1 7 (by decide)).trans d⟩

theorem At.run (h : At x j g) :
    let y := frame x 8
    y (j-12)=g.emit (x j) ∧ y (j-16)=g.next (x j) ∧ y (j-15)=true := by
  let b := x j
  have header : Fits x j 2 (b.toNat+2) := by
    intro i l
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero]
      change b=(b.toNat+2).testBit 0
      cases b <;> decide
    rw [show j+↑(1:Nat)=j+1 by omega,h.2]
    cases b <;> decide
  let empty : Class := ⟨0,1,0⟩
  have u : Guard empty x (j+↑(2:Nat)) :=
    ⟨0,by decide,fun i l => False.elim (Nat.not_lt_zero i l)⟩
  obtain ⟨v,f⟩ := u.extend 3
  have e : empty.extend v.val=v.val := by simp [empty,Class.extend,Class.word,mask]
  rw [e] at f
  have rest := header.join f (by cases b <;> decide)
  rw [show j=j-16+↑(16:Nat) by omega] at rest
  let s := g.word ||| (((b.toNat+2) ||| (v.val <<< 2)) <<< 16)
  have z : (Band.mk 21 s).Has x (j-16) := h.1.join rest (ports g).1
  obtain ⟨l,a,c,d⟩ := table g b v
  have k := z.run 8
  refine ⟨?_,?_,?_⟩
  · rw [show j-12=j-16+↑(4:Nat) by omega]
    exact (k 4 l).trans a
  · simpa using (k 0 (Nat.lt_trans (by decide) l)).trans c
  rw [show j-15=j-16+↑(1:Nat) by omega]
  exact (k 1 (Nat.lt_trans (by decide) l)).trans d

end Rule30.Two.Duplex
