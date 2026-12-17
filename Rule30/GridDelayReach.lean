import Rule30.GridDelaySignal

/-!
After the increment, a fixed set of n extra sites displays every n-bit
word while the low register has any prescribed two-bit value. The only
input varied in this proof is the literal first word of length n+2.
-/
namespace Rule30.Grid.DelayWord.Supply
open Ruler (frame)
open Reservoir (tap)
open Increment (Digit)

def top (a : Digit) (s : Bool) (t d m i : Nat) :=
  frame (snapshot a s (t+136*m)) d (tap a i)

theorem top_shift (a : Digit) (s : Bool) (t d m n : Nat) :
    top a s t d (m+2^n) n≠top a s t d m n ∧
    ∀ i<n,top a s t d (m+2^n) i=top a s t d m i := by
  have z := pulse_shift a s (t+136*m) n d
  unfold top
  rw [Nat.mul_add,←Nat.add_assoc]
  exact ⟨z.1,fun i h => z.2 _ ((Reservoir.rays a).earlier h)⟩

theorem all_high (a : Digit) (s : Bool) (t d n : Nat) (w : Nat → Bool) :
    ∃ m<2^n,∀ i<n,top a s t d m i=w i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨m,l,h⟩ := ih
    rw [Nat.pow_succ]
    by_cases e : top a s t d m n=w n
    · refine ⟨m,by omega,?_⟩
      intro i u
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with q|q
      · exact h _ q
      rw [q,e]
    refine ⟨m+2^n,by omega,?_⟩
    intro i u
    have z := top_shift a s t d m n
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with q|q
    · exact (z.2 _ q).trans (h _ q)
    rw [q]
    exact (show ∀ x y z : Bool,x≠y → y≠z → x=z by decide) _ _ _ z.1 e

theorem words (n m : Nat) (l : m<2^n) : ∃ x : Word,x.length=n ∧ pack x=m := by
  induction n generalizing m with
  | zero =>
    rw [Nat.pow_zero] at l
    exact ⟨[],rfl,by rw [pack];omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at l
    obtain ⟨x,f,p⟩ := ih (m/2) (by omega)
    refine ⟨decide (m%2=1)::x,by simp [f],?_⟩
    rw [pack,p]
    by_cases b : m%2=1 <;> simp [b] <;> omega

theorem targets (n m : Nat) (l : m<2^n) :
    ∃ x : Word,x.length=n ∧ number x=m := by
  obtain ⟨x,h,p⟩ := words n m l
  exact ⟨changes false x,by rw [change_length,h],by rw [number,onto,p]⟩

def bias (u : Word) := Order.units u.length-pack u
def anchor (u v : Word) (k : Nat) :=
  Drift.arrival v k+37536*Order.units u.length+34*bias u
def select (u v : Word) (k : Nat) (a b : Digit) :=
  (b.val+12-a.val-((Increment.residue v k).val+bias u)%4-2*(Drift.direction v).toNat)%4

theorem score (x u : Word) (e : x.length=u.length) :
    Order.score0 x u=bias u+number x := by
  have z := (Order.sum x u e).1
  have p := bounded u
  rw [e] at z
  unfold bias Order.units at *
  omega

theorem set_low (x u v : Word) (k : Nat) (a b : Digit) (e : x.length=u.length)
    (h : number x%4=select u v k a b) :
    Increment.add (Increment.sum a (digit x u v k) (Drift.direction v)) (Drift.direction v)=b := by
  apply Fin.ext
  simp only [Increment.add,Increment.sum,digit,score x u e]
  have z : (Drift.direction v).toNat≤1 := by cases Drift.direction v <;> decide
  unfold select at h
  omega

theorem emit (u v : Word) (k n : Nat) (a b : Digit) (w : Nat → Bool)
    (l : u.length=n+2) (d : Nat) (g : d≤17) :
    ∃ x : Word,x.length=u.length ∧
      Increment.Holds (frame (row x u v k a) (time x u v k+9)) 0 b ∧
      ∀ i<n,frame (row x u v k a) (time x u v k+d) (tap a i)=w i := by
  let r := select u v k a b
  let t := anchor u v k+34*r
  obtain ⟨m,p,z⟩ := all_high a (Drift.direction v) t d n w
  have l0 : r<4 := Nat.mod_lt _ (by decide)
  have l1 : r+4*m<2^u.length := by rw [l,Nat.pow_succ,Nat.pow_succ];omega
  obtain ⟨x,e,f⟩ := targets _ _ l1
  have q := (write x u v e k a).2.2.1
  rw [set_low x u v k a b e (by change number x%4=r;omega)] at q
  refine ⟨x,e,q,?_⟩
  intro i h
  have y : time x u v k=t+136*m := by
    rw [time,e,score x u e,f]
    unfold t anchor;omega
  have j := (Reservoir.bounds a i).2
  rw [generated x u v e _ _ _ _ (by omega),y]
  exact z _ h

/-- One ordinary snapshot at T+9 displays all n+2 selected bits. -/
theorem complete (u v : Word) (k n : Nat) (a b : Digit) (w : Nat → Bool)
    (l : u.length=n+2) :
    ∃ x : Word,x.length=u.length ∧
      let output := frame (row x u v k a) (time x u v k+9)
      Increment.Holds output 0 b ∧ ∀ i<n,output (tap a i)=w i :=
  emit u v k n a b w l 9 (by decide)

end Rule30.Grid.DelayWord.Supply
