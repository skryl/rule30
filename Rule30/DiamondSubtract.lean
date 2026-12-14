import Rule30.DiamondArray

/-!
The conditional updates implement binary subtraction. The borrow
out is the AND of the incoming borrow and the new data bit. The
compact schedule processes one digit per instruction. A sparser
schedule places all old and new digits on two consecutive rows.
-/
namespace Rule30.Diamond
open Diagonal.Packets
open Ground (right)

abbrev Digits := Nat → Bool

def number (a : Digits) : Nat → Nat
  | 0 => 0
  | n+1 => number a n+2^n*(a n).toNat

def tape (d : Digits) : Program := fun i => (false,!(d i))

def borrow (d : Digits) (c : Bool) (i : Nat) := eval (tape d) c i

def difference (d : Digits) (c : Bool) (i : Nat) := d i ^^ borrow d c i

theorem next_borrow (d : Digits) (c : Bool) (i : Nat) :
    borrow d c (i+1)=(borrow d c i && difference d c i) := by
  rw [borrow,eval]
  change act (false,!(d i)) (borrow d c i)=_
  unfold difference
  cases borrow d c i <;> cases d i <;> rfl

theorem arithmetic (d : Digits) (c : Bool) (n : Nat) :
    number (difference d c) n+c.toNat=number d n+2^n*(borrow d c n).toNat := by
  induction n with
  | zero => simp [number,borrow,eval]
  | succ n ih =>
    rw [number,number,next_borrow,Nat.pow_succ]
    unfold difference at *
    cases a : borrow d c n <;> cases b : d n <;>
      simp only [a,b,Bool.false_and,Bool.true_and,Bool.xor_false,Bool.false_xor,
        Bool.true_xor,Bool.xor_true,Bool.not_true,Bool.not_false,Bool.toNat_true,
        Bool.toNat_false,Nat.mul_zero,Nat.mul_one] at * <;> omega

theorem number_congr {u v : Digits} {n : Nat} (h : ∀ i<n,u i=v i) :
    number u n=number v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [number,number,h n (by omega),ih (fun i hi => h i (by omega))]

structure Bit (r : Row) (t : Nat) (j : Int) (b x : Bool) : Prop where
  incoming : right r t (j+73)=b
  old : right r (t+47) (j-1)=x
  gate : right r (t+47) j=b
  adjacent : right r (t+47) (j+1)=false
  new : right r (t+48) (j-1)=(x ^^ b)
  stop : right r (t+109) (j-89)=(x && b)
  carry : right r (t+288) (j-363)=(b && right r (t+48) (j-1))

theorem bit {r : Row} {t : Nat} {j : Int} {b x : Bool}
    (s : Step r t j b (false,!x)) : Bit r t j b x := by
  refine ⟨s.control,s.oldHigh.trans (by cases x <;> rfl),s.steer,s.guard,
    s.command.trans (by cases x <;> cases b <;> rfl),
    s.target.trans (by cases x <;> cases b <;> rfl),?_⟩
  rw [s.result,s.command]
  cases x <;> cases b <;> rfl

theorem compact (d : Digits) (c : Bool) (i : Nat) :
    Bit (seed (tape d) c) (clock i) (ray i) (borrow d c i) (d i) :=
  bit (program (tape d) c i)

theorem array (d : Digits) (c : Bool) (m : Nat) {i n : Nat} (h : i≤n) :
    Bit (seed (sparse (tape d)) c) (date n m) (ray (slot i)) (borrow d c i) (d i) :=
  bit (simultaneous _ _ _ h)

def sample (r : Row) (t : Nat) (i : Nat) := right r t (ray (slot i)-1)

theorem subtract (d : Digits) (c : Bool) (n m : Nat) :
    let r := seed (sparse (tape d)) c
    let t := date n m
    number (sample r (t+47)) n=number d n ∧
    number (sample r (t+48)) n+c.toNat=
      number (sample r (t+47)) n+2^n*(right r t (ray (slot n)+73)).toNat := by
  intro r t
  have a : number (sample r (t+47)) n=number d n :=
    number_congr (fun _ h => (array d c m (Nat.le_of_lt h)).old)
  have b : number (sample r (t+48)) n=number (difference d c) n :=
    number_congr (fun _ h => (array d c m (Nat.le_of_lt h)).new)
  refine ⟨a,?_⟩
  rw [a,b,show right r t (ray (slot n)+73)=borrow d c n from
    (array d c m (Nat.le_refl _)).incoming,arithmetic]

theorem finite (d : Digits) (c : Bool) (n : Nat) (h : ∀ i≥n,d i=false) :
    let r := seed (sparse (tape d)) c
    (∀ j<ray (slot n),r j=left j) ∧ (∀ j≥76,r j=false) := by
  refine ⟨?_,blank _ _⟩
  intro j l
  exact support _ (n:=n) (by intro i hi;rw [tape,h _ hi];rfl) c j l

end Rule30.Diamond
