import Rule30.CompassRingWindow

/-!
An even return period of the right-moving suffix grows by a factor
of at most four when three extra cells are included. The third cell
cannot supply a third consecutive doubling.
-/
namespace Rule30.Transit.Stride
open Rotor.Front.Pair.Compass
open Ruler (frame)

def Repeat (x : Row) (p : Nat) (a : Int) := ∀ j≥a, frame x p j=x j

variable {x : Row} {p : Nat} {a : Int}

theorem Repeat.later (h : Repeat x p a) (t : Nat) (j : Int) (l : a≤j) :
    frame x (t+p) j=frame x t j := by
  rw [Nat.add_comm,Ruler.add]
  exact Ruler.same h t j l

theorem Repeat.twice (h : Repeat x p a) : Repeat x (p+p) (a-1) :=
  Ring.Window.twice h

theorem Repeat.shrink (h : Repeat x p a) {b : Int} (u : a≤b) : Repeat x p b :=
  fun j l => h j (by omega)

theorem Repeat.multiple (h : Repeat x p a) (n : Nat) : Repeat x (p*n) a := by
  induction n with
  | zero => simp [Repeat,Ruler.origin]
  | succ n ih =>
    intro j l
    rw [Nat.mul_succ,h.later _ _ l,ih _ l]

def diff (x : Row) (p : Nat) (i : Int) (t : Nat) :=
  frame x (t+p) i ^^ frame x t i

theorem Repeat.diff (h : Repeat x p a) (i : Int) (b : a≤i+1) (t : Nat) :
    Stride.diff x p i t=Stride.diff x p i 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Stride.diff,show t+1+p=t+p+1 by omega,HeadPilot.tick,HeadPilot.tick,
      h.later _ (i+1) b,h.later _ (i+2) (by omega),localRule,localRule,←ih,Stride.diff]
    exact (show ∀ a b z : Bool, ((a ^^ z) ^^ (b ^^ z))=(a ^^ b) by decide) _ _ _

theorem derivative (h : Repeat x p a) (i : Int) (b : a≤i+2) (t : Nat) :
    diff x p i (t+1)=(diff x p i t ^^ (diff x p (i+1) 0 && !frame x t (i+2))) := by
  rw [←h.diff (i+1) (by omega) t,diff,show t+1+p=t+p+1 by omega,
    HeadPilot.tick,HeadPilot.tick,h.later _ (i+2) b,localRule,localRule,diff,diff]
  exact (show ∀ a b u v z : Bool,
    ((a ^^ (u || z)) ^^ (b ^^ (v || z)))=((a ^^ b) ^^ ((u ^^ v) && !z)) by decide) _ _ _ _ _

def second (x : Row) (p : Nat) (i : Int) (t : Nat) :=
  diff x (p+p) i (t+p) ^^ diff x (p+p) i t

theorem rate (h : Repeat x p a) (t : Nat) :
    second x p (a-3) (t+1)=
      (second x p (a-3) t ^^ (diff x (p+p) (a-3+1) 0 && diff x p (a-3+2) 0)) := by
  rw [second,show t+1+p=t+p+1 by omega,derivative h.twice _ (by omega),
    derivative h.twice _ (by omega),second,←h.diff (a-3+2) (by omega) t,
    show diff x p (a-3+2) t=(frame x (t+p) (a-3+2) ^^ frame x t (a-3+2)) from rfl]
  exact (show ∀ a b k u v : Bool,
    ((a ^^ (k && !u)) ^^ (b ^^ (k && !v)))=((a ^^ b) ^^ (k && (u ^^ v))) by decide) _ _ _ _ _

theorem Repeat.three (h : Repeat x p a) (even : p%2=0) : Repeat x (4*p) (a-3) := by
  have loop (t : Nat) : second x p (a-3) (t+t)=second x p (a-3) 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show t+1+(t+1)=t+t+1+1 by omega,rate h,rate h,ih]
      simp
  intro j l
  by_cases u : a-2≤j
  · rw [show 4*p=(p+p)+(p+p) by omega]
    exact h.twice.twice _ (by omega)
  rw [show j=a-3 by omega]
  have e := loop (p/2)
  rw [show p/2+p/2=p by omega,second,second,Stride.diff,Stride.diff,Stride.diff,Stride.diff,
    Nat.zero_add,Nat.zero_add,Ruler.origin,
    show p+p+(p+p)=4*p by omega] at e
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ c)=(c ^^ (b ^^ d)) → a=d by decide)
    _ _ _ _ e

theorem Repeat.stride (h : Repeat x p a) (even : p%2=0) (k : Nat) :
    Repeat x (4^k*p) (a-3*k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,show a-3*↑(k+1:Nat)=a-3*↑k-3 by omega]
    apply ih.three
    rw [Nat.mul_mod,even];simp

end Rule30.Transit.Stride
