import Rule30.BobbinLogicReturnFamilies

/-! Counter representations for controllers that leave extra zeros.
Each register has its own polarity and base. The additional multiple
of five at a cut is part of the representation of the control state. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Credit
open Reel (ticks)
set_option Elab.async false

structure Format where
  nonzero : Bool
  reserve : Nat
deriving DecidableEq, Repr

def Format.units (f : Format) : Nat → Nat
  | 0 => 5*f.reserve + (!f.nonzero).toNat
  | n+1 => 5*f.units n + f.nonzero.toNat

theorem original (n : Nat) : Format.units ⟨true,0⟩ n=count n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Format.units,count,ih]; rfl

theorem reversed (n : Nat) : Format.units ⟨false,0⟩ n=5^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Format.units,Nat.pow_succ,ih,Nat.mul_comm];rfl

theorem reserve (d n : Nat) : Format.units ⟨true,d⟩ n=count n+5^(n+1)*d := by
  induction n with
  | zero => simp [Format.units,count]
  | succ n ih =>
    rw [Format.units,count,ih,Nat.pow_succ _ (n+1),Nat.mul_comm (5^(n+1)) 5,Nat.mul_assoc 5 (5^(n+1)) d]
    change 5*(count n+5^(n+1)*d)+1=_
    omega

def amount (f : Format) (offset n : Nat) := f.units n + 5*offset

theorem amount_inj (f : Format) (c : Nat) {x y : Nat}
    (e : amount f c x=amount f c y) : x=y := by
  have g (n : Nat) : f.units n<f.units (n+1) := by
    rw [Format.units]
    cases f with
    | mk b d =>
      cases b with
      | true => simp;omega
      | false =>
        have a : 0<Format.units ⟨false,d⟩ n := by
          induction n with
          | zero => simp [Format.units]
          | succ n h => rw [Format.units];omega
        omega
  have lt {i j : Nat} (h : i<j) : f.units i<f.units j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases z : i=j
      · exact z ▸ g j
      exact Nat.lt_trans (ih (by omega)) (g j)
  unfold amount at e
  rcases Nat.lt_trichotomy x y with h|h|h
  · have := lt h;omega
  · exact h
  have := lt h;omega

structure Frame where
  word : Banks
  x : Nat
  y : Nat
deriving Repr

/-- Extra zeros at either end of each operand come from the
corresponding adjacent program word. -/
structure Zeros where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq, Repr

def Zeros.x (k : Zeros) := k.a+k.b
def Zeros.y (k : Zeros) := k.c+k.d

def pad (k : Zeros) (v : Frame) : Banks :=
  ⟨v.word.front++ticks 0 k.a,ticks 0 k.b++v.word.center++ticks 0 k.c,
    ticks 0 k.d++v.word.back⟩

theorem merge (k : Zeros) (v : Frame) (x y : Nat) :
    run (pad k v) x y=run v.word (x+k.x) (y+k.y) := by
  rw [show x+k.x=k.a+x+k.b by unfold Zeros.x;omega,
      show y+k.y=k.c+y+k.d by unfold Zeros.y;omega]
  simp only [run,body,pad,Reel.ticks_add,List.append_assoc]

def field (f g : Format) (v : Frame) (x y : Nat) :=
  run v.word (amount f v.x x) (amount g v.y y)

def stay (a b k : Nat) := 5*a+k=5*b
def push (f : Format) (a b k : Nat) := 25*a+k=f.nonzero.toNat+5*b
def pull (f : Format) (a b k : Nat) (positive : Bool) :=
  if positive then a+k=5*b
  else f.reserve+a+k=5*f.reserve+(!f.nonzero).toNat+5*b

theorem retained (f : Format) {a b k : Nat} (h : stay a b k) (x : Nat) :
    amount f a x+k=amount f b x := by
  unfold stay at h
  unfold amount
  omega

theorem pushed {f : Format} {a b k : Nat} (h : push f a b k) (x : Nat) :
    5*amount f a x+k=amount f b (x+1) := by
  unfold push at h
  rw [amount,amount,Format.units]
  omega

theorem taken (f : Format) (a x : Nat) :
    amount f a (x+1)=5*(f.units x+a)+f.nonzero.toNat := by
  rw [amount,Format.units];omega

theorem reset (f : Format) (a : Nat) :
    amount f a 0=5*(f.reserve+a)+(!f.nonzero).toNat := by
  rw [amount,Format.units];omega

theorem pulled {f : Format} {a b k : Nat} (h : pull f a b k true) (x : Nat) :
    f.units x+a+k=amount f b x := by
  rw [pull,if_pos rfl] at h
  rw [amount];omega

theorem tested {f : Format} {a b k : Nat} (h : pull f a b k false) :
    f.reserve+a+k=amount f b 0 := by
  rw [pull,if_neg (by decide)] at h
  rw [amount,Format.units];exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Credit
