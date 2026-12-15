import Rule30.CompassQueueStationCode

/-!
Binary finite differences. An anti-period at a power of two
guarantees a nonzero difference of every lower order, within
a bounded forward interval from any chosen date.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Degree
open Pulse (Word)

def diff (f : Nat → Bool) : Nat → Nat → Bool
  | 0,t => f t
  | n+1,t => diff f n t ^^ diff f n (t+1)

theorem add (f : Nat → Bool) (n m t : Nat) :
    diff f (n+m) t=diff (diff f n) m t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [←Nat.add_assoc,diff,diff,ih,ih]

theorem dyadic (f : Nat → Bool) (k t : Nat) :
    diff f (2^k) t=(f t ^^ f (t+2^k)) := by
  induction k generalizing f t with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,add,ih,ih,ih f (t+2^k),Nat.add_assoc]
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c))=(a ^^ c) by decide) _ _ _

theorem descend (f : Nat → Bool) (n m t : Nat) (h : diff f (n+m) t=true) :
    ∃ u≤m, diff f n (t+u)=true := by
  induction m generalizing t with
  | zero => exact ⟨0,Nat.le_refl _,h⟩
  | succ m ih =>
    rw [←Nat.add_assoc,diff] at h
    have a : ∀ x y : Bool, (x ^^ y)=true → x=true ∨ y=true := by decide
    rcases a _ _ h with e|e
    · obtain ⟨u,b,g⟩ := ih _ e
      exact ⟨u,by omega,g⟩
    obtain ⟨u,b,g⟩ := ih _ e
    exact ⟨u+1,by omega,by rw [show t+(u+1)=t+1+u by omega];exact g⟩

def tap (q : Panel) (k : Nat) (t : Nat) := q.stream t (q.tap k)

theorem top (q : Panel) (k t : Nat) : diff (tap q k) (2^k) t=true := by
  rw [dyadic,tap,tap,←Nat.mul_one (2^k),q.stride]
  cases q.stream t (q.tap k) <;> decide

def cube : Nat → (Word → Bool) → Bool
  | 0,g => g []
  | n+1,g => cube n (fun w => g (w++[false])) ^^ cube n (fun w => g (w++[true]))

theorem cube_congr {m : Nat} {f g : Word → Bool}
    (h : ∀ w : Word, w.length=m → f w=g w) : cube m f=cube m g := by
  induction m generalizing f g with
  | zero => exact h [] rfl
  | succ m ih =>
    rw [cube,cube]
    congr 1 <;> apply ih <;> intro w p <;> apply h <;> simp [p]

/-- The coefficient of the product of every input variable, over F₂. -/
def full (m : Nat) (g : Word → Bool) := cube m g=true

def order : Nat → Nat
  | 0 => 0
  | m+1 => order m+2^(3*m+1)

def base : Nat → Nat
  | 0 => 1
  | m+1 => base m+2^(3*m)*4

theorem small (m : Nat) : order m<2^(3*m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [order,Nat.pow_succ,Nat.mul_succ 3 m,Nat.pow_add]
    omega

theorem snoc (w : Word) (b : Bool) :
    launch 0 (w++[b])=launch 0 w+2^(3*w.length)*(4+2*b.toNat) := by
  rw [added,limit,Nat.zero_add,body,body,Nat.mul_zero,Nat.add_zero]
  omega

theorem coefficient (m : Nat) (f : Nat → Bool) (t : Nat) :
    cube m (fun w => f (t+launch 0 w))=diff f (order m) (t+base m) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    have part (b : Bool) :
        cube m (fun w => f (t+launch 0 (w++[b])))=
        diff f (order m) (t+2^(3*m)*(4+2*b.toNat)+base m) := by
      rw [←ih]
      apply cube_congr
      intro w e
      rw [snoc,e]
      congr 1
      omega
    rw [cube,part,part,order,add,dyadic,base,Nat.pow_succ]
    simp only [Bool.toNat_false,Bool.toNat_true]
    congr 2 <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Degree
