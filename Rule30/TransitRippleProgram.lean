import Rule30.TransitRippleWire

/-!
A second use of the same raw sites. At the 128-tick clock take
A, B, D, then all upper rays in order. Each chosen pair of lower
addresses controls a signed Toffoli update at any higher address
with suitable fixed values on the other lower sites. All cases
recur on every encoded orbit. Unobserved spacers can differ.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)
open Ruler.Tapped.Flow (Bits Digital)
open Arithmetic (Tape Agree)

def Low.site (q : Low) : Nat → Int
  | 0 => 19
  | 1 => 17
  | 2 => 15
  | j+3 => q.rail.ray j

def State.line (s : State) : Bits := fun k j => frame s.encode (128*k) (s.q.site j)

namespace State
variable (s : State)

theorem sites (k : Nat) : (s.iter k).q.rail=s.q.rail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (s.iter (k+1)).q.rail=_
    rw [iter,next]
    exact (s.iter k).q.same.trans ih

theorem cells (k : Nat) :
    s.line k 0=(s.iter k).q.a ∧ s.line k 1=(s.iter k).q.b ∧ s.line k 2=(s.iter k).q.d := by
  simp only [line,s.forever,Low.site]
  obtain ⟨_,_,d,_,b,_,a⟩ := (s.iter k).ready.cells
  exact ⟨a,b,d⟩

theorem upper (k i : Nat) : s.line k (i+3)=window (s.iter k).q 0 (s.iter k).y i := by
  rw [line,Low.site,s.forever,window.zero,sample,s.sites]

theorem digital : Digital s.line := by
  intro i k
  match i with
  | 0 =>
    rw [(s.cells _).1,(s.cells k).1]
    rfl
  | 1 =>
    rw [(s.cells _).2.1,(s.cells k).2.1]
    change ((s.iter k).q.next.next.b)=_
    simp only [Low.next,Bool.not_not,Bool.xor_assoc]
    cases (s.iter k).q.a <;> simp
  | 2 =>
    rw [(s.cells _).2.2,(s.cells k).2.2,s.low,s.low,Low.iter_add]
    exact (s.q.iter k).opposite
  | j+3 =>
    rw [s.upper,s.upper,Nat.pow_add,Nat.mul_comm (2^j),s.iter_add,
      show 2^3=8 by decide,cycle]
    exact window.digital (s.iter k).q 0 j (s.iter k).y

theorem program (k : Nat) : Lag.advance s.line (s.line k)=s.line (k+1) :=
  Lag.advance.follows s.digital k

/-- The command-line bit D and any other selected operand, or
two arbitrary upper bits. The target is a physical ray read at
this launch and again exactly 128 ticks later. -/
theorem gate {a b n : Nat} (lt : a<b) (hi : b<n) : Lag.Gate s.line a b n :=
  Lag.operation s.digital lt hi

theorem all (m : Nat) (w : Tape) :
    ∃ k, k<2^m ∧ ∀ u, Agree m (s.line (k+2^m*u)) w := Lag.assign s.digital m w

end State
end Rule30.Transit.Ripple
