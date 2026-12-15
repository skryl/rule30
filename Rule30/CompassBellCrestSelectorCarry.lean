import Rule30.CompassBellCrestSelectorCascadeRun

/-!
A finite difference in each fresh high site integrates the incoming
time trace over GF(2). A power of two of these operations gives a
literal delayed sample after the earlier term is subtracted.
-/
namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

abbrev Signal := Nat → Bool

def add (f g : Signal) : Signal := fun t => f t ^^ g t
def diff (f : Signal) : Signal := fun t => f t ^^ f (t+1)

def accumulate (f : Signal) : Signal
  | 0 => false
  | t+1 => accumulate f t ^^ f t

def lift : Nat → Signal → Signal
  | 0,f => f
  | n+1,f => accumulate (lift n f)

def drop : Nat → Signal → Signal
  | 0,f => f
  | n+1,f => drop n (diff f)

theorem integrate (f : Signal) : diff (accumulate f)=f := by
  funext t
  rw [diff,accumulate]
  exact (show ∀ a b : Bool,(a ^^ (a ^^ b))=b by decide) _ _

theorem inverse (m : Nat) (f : Signal) : drop m (lift m f)=f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [drop,lift,integrate,ih]

theorem compose (m n : Nat) (f : Signal) : drop (m+n) f=drop m (drop n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,drop,ih];rfl

theorem double (k : Nat) (f : Signal) (t : Nat) :
    drop (2^k) f t=(f t ^^ f (t+2^k)) := by
  induction k generalizing f t with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,compose,ih,ih,ih,Nat.add_assoc]
    exact (show ∀ a b c : Bool,((a ^^ b) ^^ (b ^^ c))=(a ^^ c) by decide) _ _ _

theorem delayed (k : Nat) (f : Signal) (t : Nat) :
    (lift (2^k) f t ^^ lift (2^k) f (t+2^k))=f t := by
  rw [←double,inverse]

theorem cutoff (m : Nat) (f : Signal) (t : Nat) (h : t<m) : lift m f t=false := by
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    rw [lift]
    induction t with
    | zero => rfl
    | succ t j => rw [accumulate,j (by omega),ih t (by omega)];rfl

theorem late (k : Nat) (f : Signal) (t : Nat) (h : t<2^k) :
    lift (2^k) f (t+2^k)=f t := by
  have e := delayed k f t
  rw [cutoff _ _ _ h,Bool.false_xor] at e
  exact e

theorem linear (f g : Signal) :
    add (accumulate f) (accumulate g)=accumulate (add f g) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [add,accumulate,accumulate,accumulate,←ih,add,add]
    exact (show ∀ a b c d : Bool,((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) by decide)
      _ _ _ _

theorem distribute (m : Nat) (f g : Signal) :
    add (lift m f) (lift m g)=lift m (add f g) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lift,lift,lift,linear,ih]

theorem higher (m : Nat) (f : Signal) : lift m (accumulate f)=lift (m+1) f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lift,ih];rfl

end Rule30.HiddenTile.Selector.Cascade
