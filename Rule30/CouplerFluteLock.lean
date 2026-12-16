import Rule30.CouplerFluteReport

/-! A finite eastern prefix can force a permanently silent output
while the rest of the eastern half keeps evolving without constraints.
The invariant is obtained from three exact 16-tick preimage rounds. -/
namespace Rule30.Coupler.Flute
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v : Nat}

open Center.Masks (pre pre_step repeatBlock repeat_bit)
set_option exponentiation.threshold 131072

def back (mask : Nat) (t : Nat) : Nat → Nat
  | 0 => mask
  | n+1 => pre 13 (driver.testBit (t%16)) (back mask (t+1) n)

def before (mask : Nat) := back mask 0 16

def lowFour : Nat := repeatBlock 16 1 9

def basin : Nat → Nat
  | 0 => lowFour
  | n+1 => lowFour &&& before (basin n)

def locked : Nat := basin 3
def landing : Nat := before locked
def Lock (x : Row) (a : Int) := locked.testBit (word x a 13)=true
def Land (x : Row) (a : Int) := landing.testBit (word x a 13)=true

set_option maxHeartbeats 6500000 in
theorem closedLock : basin 4=locked := by decide +kernel

theorem rewind (h : Ready x a) (mask : Nat)
    (e : (back mask t n).testBit (word (run x t) a 13)=true) :
    mask.testBit (word (run x (t+n)) a 13)=true := by
  induction n generalizing t with
  | zero => exact e
  | succ n ih =>
    rw [show t+(n+1)=(t+1)+n by omega]
    apply ih
    rw [back,←power h t] at e
    have v := pre_step (run x t) (a-1) 13 (back mask (t+1) n)
    rw [show a-1+1=a by omega] at v
    exact v e

theorem landed (h : Ready x a) (e : Land x a) : Lock (run x 16) a := by
  exact rewind (t:=0) (n:=16) h locked e

theorem loop (e : Lock x a) : Land x a := by
  rw [Lock,←closedLock,basin,Nat.testBit_and,Bool.and_eq_true] at e
  exact e.2

theorem shorter (x : Row) (a : Int) (d : m≤n) :
    word x a n%2^m=word x a m := by
  induction d with
  | refl => exact Nat.mod_eq_of_lt (short ..)
  | step l ih => rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l),crop,ih]

theorem zeroWord (e : Lock x a) : word x a 4=0 := by
  rw [Lock,←closedLock,basin,Nat.testBit_and,Bool.and_eq_true] at e
  have q := e.1
  rw [lowFour,repeat_bit,show (16:Nat)=2^4 by rfl,shorter _ _ (by decide),show (1:Nat)=2^0 by rfl,
    Nat.testBit_two_pow,Bool.and_eq_true,decide_eq_true_eq] at q
  exact (of_decide_eq_true q.2).symm

theorem lockedCount (e : Lock x a) : count x a=1 := by
  have q : ∀w : Fin 64,w.val%16=0 → level (w.val/2)=1 := by decide +kernel
  have d := q ⟨word x a 6,short ..⟩
  dsimp only at d
  rw [tail,show (16:Nat)=2^4 by rfl,shorter _ _ (by decide)] at d
  exact d (zeroWord e)

theorem forever (h : Ready x a) (e : Lock x a) (k : Nat) :
    Lock (run x (16*k)) a := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact landed (ready h k) (loop ih)

theorem sustained (h : Ready x a) (e : Lock x a) (k : Nat) : source x a k=1 :=
  lockedCount (forever h e k)

theorem noCall (h : Ready x a) (e : Lock x a) (t : Nat) : ¬Report x a t := by
  apply (quiet h).mpr _ t
  intro k
  rw [←select,sustained h e]
  decide

end Rule30.Coupler.Flute
