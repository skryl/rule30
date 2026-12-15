import Rule30.TwoSixValveFixedSimulation

/-!
A four-site stationary alarm with two jointly editable controls.
On tick ten replace physical sites 8 and 9 by arbitrary independent
bits. Even when both are overwritten the alarm reports exactly
the NOR of the two new bits, and only at the following tick.
-/
namespace Rule30.Two.Six.Valve.Rotor.Joint
open Plan.Pinned (Alternating)
open Packet (Has evolve)

def code (x y : Bool) := 16783+2048*x.toNat+8192*y.toNat
def detector : Detector := ⟨5,[true,true,false,true],by decide⟩
def stripe (j : Int) := decide (j%2=0)
def replace (u : Row) (a b : Bool) : Row := fun j =>
  if j=8 then a else if j=9 then b else u j

def trial (u : Row) (a b : Bool) (t : Nat) :=
  if t<10 then run u t else run (replace (run u 10) a b) (t-10)

def control (x y : Bool) := 0x55555555+2^32*code x y

structure Front (u : Row) (x y : Bool) : Prop where
  striped : ∀ j : Int, j≤0 → u j=stripe j
  region : Has u (-32) 96 (control x y)

variable {u : Row} {x y : Bool}

theorem sites (u : Row) (a b : Bool) :
    trial u a b 10 8=a ∧ trial u a b 10 9=b ∧
    ∀ j, j≠8 → j≠9 → trial u a b 10 j=run u 10 j := by
  refine ⟨rfl,rfl,?_⟩
  intro j e f
  change replace _ _ _ _=_
  rw [replace,if_neg e,if_neg f]

private theorem persists (h : ∀ j : Int, j≤0 → u j=stripe j) (t : Nat) :
    ∀ j : Int, j≤0 → run u t j=stripe j := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro j l
    rw [run,Rule30.step,ih _ l,ih _ (by omega),localRule]
    by_cases e : j=0
    · subst j;simp [stripe]
    rw [ih _ (by omega)]
    by_cases q : j%2=0
    · simp [stripe,q,show (j-1)%2≠0 by omega]
    simp [stripe,q,show (j-1)%2=0 by omega,show (j+1)%2=0 by omega]

theorem Front.quiet (h : Front u x y) (a b : Bool) {t : Nat} (l : 37≤t) :
    ¬detector.fires (trial u a b t) := by
  let v := replace (run u 10) a b
  have str (j : Int) (s : j≤0) : v j=stripe j := by
    rw [show v=replace _ _ _ from rfl,replace,if_neg (by omega),if_neg (by omega),
      persists h.striped 10 _ s]
  have k : Alternating v 0 := by
    refine ⟨str _ (by omega),?_⟩
    intro j l
    rw [str _ (by omega),str _ l,Bool.eq_iff_iff]
    simp only [stripe,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  have pin := Plan.Pinned.spread (Plan.Pinned.pin_of_alternating k) 3
  have f : run (run v 27) (t-37) 6=true := pin (t-37)
  have g : run (run v 27) (t-37+1) 6=true := pin (t-37+1)
  have d : run (run v 27) (t-37) 5=false := by
    rw [run,Rule30.step,localRule,f,Bool.true_or] at g
    change ((run (run v 27) (t-37) 5) ^^ true)=true at g
    simpa using g
  rw [←run_add,show 27+(t-37)=t-10 by omega] at d
  intro r
  have z : trial u a b t 5=true := r ⟨0,by decide⟩
  rw [trial,if_neg (by omega)] at z
  exact Bool.noConfusion (d.symm.trans z)

end Rule30.Two.Six.Valve.Rotor.Joint
