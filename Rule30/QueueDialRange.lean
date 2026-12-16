import Rule30.QueueDialShift

/-!
One pair of initial reference rows for all prefixes fitting a
specified width and odd common multiple. Taking the product covers
all weights. Taking just one factor covers a fixed weight while
making the strobe depend on length alone.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Range
open Compass.Pulse (Word)
open Train (input pairs ones epoch)

def price (r : Nat) := 2*Binary.body (pairs (r+1))+5

structure Plan where
  width : Nat
  long : 289≤width
  budget : Nat
  odd : budget%2=1

def product : Nat → Nat
  | 0 => price 0
  | n+1 => product n*price (n+1)

theorem positive (r : Nat) : 0<price r := by unfold price;omega
theorem oddPrice (r : Nat) : price r%2=1 := by unfold price;omega

theorem member (r n : Nat) (l : r≤n) : price r∣product n := by
  induction n with
  | zero => rw [show r=0 by omega];exact Nat.dvd_refl _
  | succ n ih =>
    rw [product]
    rcases Nat.lt_or_eq_of_le l with h|h
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _
    rw [h]
    exact Nat.dvd_mul_left ..

theorem oddProduct (n : Nat) : product n%2=1 := by
  induction n with
  | zero => exact oddPrice _
  | succ n ih => rw [product,Nat.mul_mod,ih,oddPrice]

def wide (n : Nat) (p : 289≤n) := Plan.mk n p (product n) (oddProduct n)
def fixed (n : Nat) (p : 289≤n) (r : Nat) := Plan.mk n p (price r) (oddPrice r)

def original (n : Nat) := 2*n+1
def depth (n : Nat) := original n+1
def Fits (p : Plan) (xs : Word) := xs.length≤p.width ∧ price (ones xs)∣p.budget

theorem fitsWide (n : Nat) (p : 289≤n) (xs : Word) (l : xs.length≤n) :
    Fits (wide n p) xs := by
  have f : ∀w:Word,ones w≤w.length := by
    intro w
    induction w with
    | nil => exact Nat.le_refl _
    | cons b w ih =>
      rw [ones,List.length_cons]
      cases b <;> simp [Bool.toNat] <;> omega
  exact ⟨l,member _ _ (Nat.le_trans (f _) l)⟩

theorem fitsFixed (n : Nat) (p : 289≤n) (r : Nat) (xs : Word)
    (l : xs.length≤n) (e : ones xs=r) : Fits (fixed n p r) xs :=
  ⟨l,e.symm ▸ Nat.dvd_refl _⟩

variable (p : Plan) (xs : Word)

def index := depth p.width
def date := 26*(2^(original p.width)*p.budget)
def power := 2*(p.width-xs.length)
def multiple := 13*(p.budget/price (ones xs))
def rate := Shift.scale (power p xs) (multiple p xs)
def phase := rate p xs*Binary.age 0 (input xs true)
def wait := 2*rate p xs*epoch xs

theorem high : 580≤index p := by have := p.long;unfold index depth original;omega

theorem fixedMultiple (n r : Nat) (h : 289≤n) (e : ones xs=r) :
    multiple (fixed n h r) xs=13 := by
  unfold multiple fixed
  dsimp only
  rw [e,Nat.div_self (positive _),Nat.mul_one]

variable (f : Fits p xs)
include f

theorem exactMul : multiple p xs*price (ones xs)=13*p.budget := by
  rw [multiple,Nat.mul_assoc,Nat.div_mul_cancel f.2]

theorem scaleOdd : multiple p xs%2=1 := by
  have a := congrArg (fun i : Nat => i%2) (exactMul p xs f)
  dsimp only at a
  rw [Nat.mul_mod,oddPrice,Nat.mul_one,Nat.mod_mod,Nat.mul_mod,p.odd] at a
  exact a

theorem rankEq : power p xs+Train.rank xs=index p := by
  have a := f.1
  unfold Train.rank Train.count power index depth original
  omega

theorem fitsTime : 2*phase p xs+wait p xs=date p := by
  have d : power p xs+Train.count xs=original p.width := by
    have a := rankEq p xs f
    unfold Train.rank index depth at a
    omega
  have e : Binary.age 0 (input xs true)+epoch xs=2^(Train.count xs)*price (ones xs) :=
    Train.positiveAge xs
  rw [phase,wait,←Nat.mul_assoc,←Nat.mul_add,e,date,←d,Nat.pow_add,rate,Shift.scale]
  have x := exactMul p xs f
  simp only [Nat.mul_assoc]
  rw [Nat.mul_left_comm (multiple p xs) (2^Train.count xs),x]
  rw [Nat.mul_left_comm (2^Train.count xs) 13,Nat.mul_left_comm (2^power p xs) 13,←Nat.mul_assoc]

theorem within : 2*phase p xs≤date p := by have := fitsTime p xs f;omega

omit f in
theorem aligned : (2*phase p xs)%13=0 := by
  unfold phase rate Shift.scale multiple
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right 13 _) _) _) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Range
