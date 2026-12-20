import Rule30.CoarsePhysical

/-!
Full-shift, disjoint-block coarse graining with arbitrary time
scale and signed drift. Following the east edge after a multiple
of the width cancels the drift, whatever its sign.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {f : Rule} {g : Corner} {s : Int}

def Determines (f : Rule) (m p : Nat) (s : Int) (d : Tape → α) : Prop :=
  ∀ x y, SameAt m d x y 0 → SameAt m d (run f x p) (run f y p) s

def shift (o : Int) (x : Row) : Row := fun i => x (o+i)

theorem shifted (f : Rule) (o : Int) (x : Row) (t : Nat) (i : Int) :
    run f (shift o x) t i = run f x t (o+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,ih,Int.add_sub_assoc,Int.add_assoc]

theorem move (f : Rule) (o : Int) (x : Row) (t : Nat) (i : Int) :
    window (run f (shift o x) t) i=window (run f x t) (o+i) := by
  funext j
  simp only [window,shifted,Int.add_sub_assoc]

theorem Determines.later (h : Determines f m p s d) {x y : Row}
    (eq : SameAt m d x y 0) (n : Nat) :
    SameAt m d (run f x (p*n)) (run f y (p*n)) (s*n) := by
  induction n with
  | zero => simpa [run] using eq
  | succ n ih =>
    let u := run f x (p*n)
    let v := run f y (p*n)
    have b : SameAt m d (shift (s*n) u) (shift (s*n) v) 0 := by
      intro k
      have e := move f (s*n) u 0 (0+k*m)
      have a := move f (s*n) v 0 (0+k*m)
      simp only [run,Int.zero_add] at e a
      rw [Int.zero_add,e,a]
      exact ih k
    intro k
    have g := h _ _ b k
    rw [move,move] at g
    unfold u v at g
    rw [Nat.mul_succ,run_add,run_add,Int.natCast_succ,Int.mul_add,Int.mul_one,Int.add_assoc]
    exact g

theorem Determines.aligned (h : Determines (left g) m p s d) {a b : Tape}
    (eq : SameAt m d (join a x) (join b y) 0) (n : Nat) :
    d (motion g a (p*m*n) x)=d (motion g b (p*m*n) y) := by
  have q := h.later eq (n*m) (((p:Int)-s)*n)
  have e : s*↑(n*m) + (((p:Int)-s)*n)*m = ↑(p*(n*m)) := by
    simp only [Int.natCast_mul,Int.sub_mul,Int.mul_assoc]
    omega
  rw [e,frame,frame] at q
  rw [Nat.mul_assoc,Nat.mul_comm m n]
  exact q

end Rule30.Coarse
