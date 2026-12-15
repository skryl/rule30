import Rule30.TwoSixValveNativeFixture

/-!
An autonomous two-test branch with two independently editable
input sites. All positions in this file are relative to a frame
moving right by one cell each tick. Positions below zero are free.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Ruler (frame)
open Packet (evolve)
open Native (Suffix)

def code (x y : Bool) := 1711+256*x.toNat+16*y.toNat

def seed (x y : Bool) (tail : Row) : Row := fun j =>
  if j<0 then tail j else (code x y).testBit j.toNat

def Held (u : Row) (x y : Bool) := Suffix u 0 (code x y)

variable {x y : Bool} {u : Row} {i : Nat}

theorem placed (x y : Bool) (tail : Row) : Held (seed x y tail) x y := by
  intro i
  simp [seed,show ¬(i:Int)<0 by omega]

theorem literals (x y : Bool) (tail : Row) (j : Int) :
    seed x y tail j=
    if j=8 then x else if j=4 then y else seed false false tail j := by
  have h (i : Nat) : (code x y).testBit i=
      if i=8 then x else if i=4 then y else (code false false).testBit i := by
    by_cases l : i<11
    · exact (show ∀ x y : Bool, ∀ k : Fin 11, (code x y).testBit k.val=
          if k.val=8 then x else if k.val=4 then y else (code false false).testBit k.val
          by decide +kernel) x y ⟨i,l⟩
    have t (a b : Bool) := Nat.testBit_lt_two_pow (i:=i) (show code a b<2^i from
      Nat.lt_of_lt_of_le (show code a b<2^11 by decide +revert +kernel)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [t,t,if_neg (by omega),if_neg (by omega)]
  by_cases l : j<0
  · simp [seed,l,show j≠8 by omega,show j≠4 by omega]
  rw [seed,seed,if_neg l,if_neg l,h]
  simp only [show j.toNat=8 ↔ j=8 by omega,show j.toNat=4 ↔ j=4 by omega]

theorem reset (x y : Bool) : evolve (code x y) 64=code x y := by
  decide +revert +kernel

theorem Held.phase (h : Held u x y) (t i : Nat) :
    frame u t i=(evolve (code x y) (t%64)).testBit i := by
  simpa using (Suffix.repeatAt h (reset x y) t i).symm

theorem Held.restore (h : Held u x y) (k : Nat) : Held (frame u (64*k)) x y := by
  intro j
  rw [Int.zero_add,h.phase,Nat.mul_mod_right,evolve]

theorem Held.first (h : Held u x y) :
    frame u 6 0=true ∧ frame u 6 1=y ∧ frame u 6 2=(!x) := by
  have q (x y : Bool) :
      let v := evolve (code x y) 6
      v.testBit 0=true ∧ v.testBit 1=y ∧ v.testBit 2=(!x) := by decide +revert +kernel
  exact ⟨(h.phase 6 0).trans (q ..).1,(h.phase 6 1).trans (q ..).2.1,
    (h.phase 6 2).trans (q ..).2.2⟩

/-- Changing either raw control at tick six changes exactly
the Boolean argument supplied to the next local rule. -/
def replace (u : Row) (a b : Bool) : Row := fun j =>
  if j=1 then a else if j=2 then b else u j

theorem Held.effect (h : Held u x y) (a b : Bool) :
    frame (replace (frame u 6) a b) 1 0=(!(a || b)) := by
  change localRule (frame u 6 0) a b=_
  rw [h.first.1,localRule]
  cases a <;> cases b <;> rfl

theorem Held.second (h : Held u x y) : frame u 7 0=(x && !y) := by
  have e : replace (frame u 6) y (!x)=frame u 6 := by
    funext j
    unfold replace
    split
    · subst j;exact h.first.2.1.symm
    split
    · subst j;exact h.first.2.2.symm
    rfl
  have g := h.effect y (!x)
  rw [e,←Ruler.add] at g
  exact g.trans ((show ∀ x y : Bool, (!(y || !x))=(x && !y) by decide) x y)

end Rule30.Two.Six.Valve.Rotor
