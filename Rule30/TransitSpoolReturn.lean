import Rule30.TransitSpoolRead
import Rule30.Cascade

/-!
A blank right tail gives a simultaneous return of the whole active
strip, uniformly over all initial data. Going forward by the remaining
part of the period gives the required preimage of any launch.
-/
namespace Rule30.Transit.Spool
open Ruler (frame)

def Blank (x : Row) (h : Nat) := ∀ j : Int, ↑h≤j → x j=false
def period (h k : Nat) := 2^(h+k+3)

variable {x y z : Row} {h k t u : Nat}

theorem period.long (h k : Nat) : h<period h k :=
  Nat.lt_trans (by omega : h<h+k+3) (Nat.lt_two_pow_self)

theorem Blank.keep (b : Blank x h) (t : Nat) : Blank (frame x t) h := by
  intro j l
  have q := Cascade.ahead x (↑h-1) (fun i g => b i (by omega)) t
    (↑h-1-j) (by omega)
  rwa [Cascade.frame,show ↑h-1+↑t-(↑h-1-j)=j+↑t by omega] at q

theorem Blank.return (b : Blank x h) (k t : Nat) (j : Int) (v : -2-↑k≤j) :
    frame x (t+period h k) j=frame x t j := by
  have q := Cascade.prefix_period x (↑h) (fun i g => b i (by omega)) (h+k+3) t
    (↑h-j) (by omega)
  rw [Cascade.frame,Cascade.frame,show ↑h+↑t-(↑h-j)=j+↑t by omega,
    show ↑h+↑(t+2^(h+k+3):Nat)-(↑h-j)=j+↑(t+2^(h+k+3):Nat) by omega] at q
  exact q

theorem Blank.repeat (b : Blank x h) (k t r : Nat) (j : Int) (v : -2-↑k≤j) :
    frame x (period h k*r+t) j=frame x t j := by
  induction r with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ r ih =>
    rw [Nat.mul_succ,Nat.add_right_comm,b.return k _ j v,ih]

theorem rewind {s : Nat} (b : Blank x h) (e : ∀ j≥0, y j=frame x s j)
    (l : s≤h) (k : Nat) :
    let v := frame y (period h k-s)
    (∀ j≥0, v j=x j) ∧ ∀ t (j : Int), -2-↑k≤j →
      frame v (s+t) j=frame y t j := by
  have a := period.long h k
  have c : Blank y h := by
    intro j g
    rw [e _ (by omega),(b.keep s) _ g]
  constructor
  · intro j g
    rw [Ruler.same e _ j g,←Ruler.add,Nat.add_sub_of_le (by omega),
      ← Nat.zero_add (period h k),b.return k _ j (by omega),Ruler.origin]
  intro t j g
  rw [←Ruler.add,show period h k-s+(s+t)=t+period h k by omega,c.return k _ j g]

end Rule30.Transit.Spool
