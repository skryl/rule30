import Rule30.TransitSenseSpan

/-!
No external resets. At every full source return all input cells
are back in place, including the carry controlling the receiver.
A common longer clock restores every program cell and the target.
-/
namespace Rule30.Transit.Sense
open Arithmetic (Tape)
open Ruler (frame)

variable {x : Row} {a : Int} {n : Nat}

def period (n d : Nat) := 2^(n+1)*2^(2*d)

theorem Level.source (h : Level x a n) (d : Nat) (y : Tape) (z : Bool) (k t l : Nat)
    (i : Int) (hi : a≤i) :
    frame (patch x a d y z k) (t+2^(n+1)*l) i = frame x (k+t) i := by
  rw [unaltered _ _ _ _ _ _ _ _ hi]
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc,h.returns _ _ hi,Nat.add_assoc,ih]

theorem Level.cycle (h : Level x a n) (d : Nat) (y : Tape) (z : Bool) (k t : Nat)
    (i : Int) (hi : a-↑(2*d)≤i) :
    frame (patch x a d y z k) (t+period n d) i = frame (patch x a d y z k) t i := by
  let v := patch x a d y z k
  have aux (u : Nat) (j : Int) :
      Cascade.frame v (a-1) u j = frame v u (a-1-j) := by
    rw [Cascade.frame,frame,show a-1+↑u-j=a-1-j+↑u by omega]
  have rep (j : Int) (hj : j<0) :
      Cascade.frame v (a-1) (0+2^(n+1)) j = Cascade.frame v (a-1) 0 j := by
    rw [aux,aux]
    have lo : a≤a-1-j := by omega
    simp [v,unaltered _ _ _ _ _ _ _ _ lo,h.returns _ _ lo]
  have u := Cascade.repeat_from_tail v (a-1) 0 (2^(n+1)) rep (2*d) t (a-1-i) (by omega)
  rw [aux,aux,show a-1-(a-1-i)=i by omega,Nat.zero_add] at u
  exact u

theorem Level.replay (h : Level x a n) (d : Nat) (y : Tape) (z : Bool) (k t l : Nat)
    (i : Int) (hi : a-↑(2*d)≤i) :
    frame (patch x a d y z k) (t+period n d*l) i = frame (patch x a d y z k) t i := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.mul_succ,← Nat.add_assoc,h.cycle _ _ _ _ _ _ hi,ih]

theorem Level.restored (h : Level x a n) (d : Nat) (y : Tape) (z : Bool) (k l : Nat)
    (i : Int) (hi : a-↑(2*d)≤i) :
    frame (patch x a d y z k) (period n d*l) i = patch x a d y z k i := by
  simpa only [Nat.zero_add,Ruler.origin] using h.replay d y z k 0 l i hi

theorem Level.sense (h : Level x a n) (d : Nat) (y : Tape) (z : Bool) (l : Nat) :
    output x a d y z (2^(n+1)+period n d*l) = output x a d y z (2^(n+1)) := by
  funext k
  exact h.replay _ _ _ _ _ _ _ (Int.le_refl _)

/-- A single fixed receiver separates any pair of phases different
modulo 2^n. The same patch works at every replay without reloading. -/
theorem Level.pair (h : Level x a n) {k l : Nat} (distinct : k%2^n ≠ l%2^n) :
    ∃ d y z, 2^n ≤ d ∧ d < 2^(n+1) ∧
      ∀ m, output x a d y z (2^(n+1)+period n d*m) k = false ∧
           output x a d y z (2^(n+1)+period n d*m) l = true := by
  let f : Time.Line := fun t => decide (t%2^n=l%2^n)
  have rep : Time.Repeat f (2^n) := fun t => by simp [f,Nat.add_mod_right]
  let L : Time.Line → Bool := fun u => u k ^^ u l
  have linear (u v) : L (Time.sum u v)=(L u ^^ L v) := by
    exact (show ∀ a b c d : Bool,
      ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _
  obtain ⟨d,y,lo,hi,e⟩ := (h.span rep).hit linear (by simp [f,L,distinct])
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos n) lo
  simp only [L,toggle x a pos _ true] at e
  refine ⟨d,y,output x a d y false (2^(n+1)) k,lo,hi,fun m => ?_⟩
  rw [h.sense,toggle x a pos,toggle x a pos _ _ _ l]
  exact (show ∀ u v : Bool, ((true ^^ u) ^^ (true ^^ v))=true →
    (u ^^ u)=false ∧ (u ^^ v)=true by decide) _ _ e

end Rule30.Transit.Sense
