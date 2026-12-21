import Rule30.BobbinLogicTailPrimeEpochTurnAction

/-!
With quotient four and two independent raw inputs the 17-ray
controller repeatedly combines the selected order and the tag. A
fifth cell receives two consecutive Boolean functions. With three
more initially clear cells, two neighboring raw cells receive NOR.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Turn
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ruler (frame)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

variable {s : Tape} {m w k : Nat} {b c p : Bool}

def double (b : Bool) := (instruction (!b)).reverse++(instruction b).reverse

theorem two (b : Bool) (s : Tape) :
    frame (board b s) 48=board b (fillTrace (double b) s) := by
  rw [show 48=24+24 by rfl,Ruler.add,beat,beat,Bool.not_not,double,fill_append]
  rfl

/-- The integer is the entire finite tape. It is never masked. -/
def number (b : Bool) (w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => Repeat.manyBits (double b) (number b w k)

theorem series (b : Bool) (w k : Nat) :
    frame (board b w.testBit) (48*k)=board b (number b w k).testBit := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];rfl
  | succ k ih => rw [Nat.mul_succ,Ruler.add,ih,two,Repeat.many_ok,number]

theorem after (b : Bool) (w k t : Nat) :
    register (board b w.testBit) (48*k+t)=register (board b (number b w k).testBit) t := by
  rw [register,Ruler.add,series]
  rfl

theorem again (h : Same m s w.testBit) (r : Same m (number b w k).testBit w.testBit)
    (j t : Nat) :
    Same m (register (board b s) (48*k*j+t)) (register (board b w.testBit) t) := by
  induction j generalizing t with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    exact (carry b t).mpr h
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_assoc]
    have u := ih (48*k+t)
    rw [after] at u
    exact u.trans ((carry b t).mpr r)

def seed (c p : Bool) := 14+c.toNat+16*p.toNat

theorem tag (c p : Bool) :
    Same 4 (seed c p).testBit (Resume.code c 4) := by
  have t : ∀c p, ∀j : Fin 4, (seed c p).testBit j.val=Resume.code c 4 j.val := by
    decide +kernel
  exact fun j l => t c p ⟨j,l⟩

private theorem restore (b c p : Bool) :
    Same 5 (number b (seed c p) 8).testBit (seed c p).testBit := by
  have t : ∀j : Fin 5, (number b (seed c p) 8).testBit j.val=(seed c p).testBit j.val := by
    cases b <;> cases c <;> cases p <;> decide +kernel
  exact fun j l => t ⟨j,l⟩

private theorem outputs (b c p : Bool) :
    let z := number b (seed c p) 1
    z.testBit 4=(p ^^ (c || b)) ∧
    (z.testBit 4 ^^ (z.testBit 3 || z.testBit 2))=(p ^^ (c && !b)) := by
  decide +revert +kernel

/-- Order b controls the physical transition of the same cell that
receives the OR, regardless of the independent payload p. -/
theorem combine (b : Bool) (h : Same 5 s (seed c p).testBit) (j : Nat) :
    register (board b s) (384*j+48) 4=(p ^^ (c || b)) ∧
    register (board b s) (384*j+49) 4=(p ^^ (c && !b)) := by
  have r := again h (restore b c p) j 48
  rw [show 48=48*1+0 by rfl,after,origin] at r
  rw [show 384*j+49=384*j+48+1 by omega,gate _ (384*j+48),show 384=48*8 by rfl,
    r 4 (by decide),r 3 (by decide),r 2 (by decide)]
  exact outputs _ _ _

private theorem restorePair (b c : Bool) :
    Same 8 (number b (seed c false) 16).testBit (seed c false).testBit := by
  have t : ∀j : Fin 8,
      (number b (seed c false) 16).testBit j.val=(seed c false).testBit j.val := by
    cases b <;> cases c <;> decide +kernel
  exact fun j l => t ⟨j,l⟩

/-- Two adjacent raw cells both carry NOR. This is also a two-cell
boundary signal for the untouched continuation. -/
theorem nor (b : Bool) (h : Same 8 s (seed c false).testBit) (j : Nat) :
    register (board b s) (768*j+48) 6=(!(c || b)) ∧
    register (board b s) (768*j+48) 7=(!(c || b)) := by
  have t : ∀b c : Bool, let z := number b (seed c false) 1
      z.testBit 6=(!(c || b)) ∧ z.testBit 7=(!(c || b)) := by decide +kernel
  have r := again h (restorePair b c) j 48
  rw [show 48=48*1+0 by rfl,after,origin] at r
  rw [show 768=48*16 by rfl,r 6 (by decide),r 7 (by decide)]
  exact t _ _

end Field.Pair.Prime.Epoch.Half.Memory.Turn
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
