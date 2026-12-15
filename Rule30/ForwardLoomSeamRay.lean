import Rule30.ForwardLoomSeamResult

/-! The rightmost difference carries the original contact away
from the station. The entire row to its right is independent of
the current and all future inputs. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def East (x y : Row) (a : Int) := ∀ i>a,x i=y i

variable {x y : Row} {a : Int}

theorem East.move (h : East x y a) : East (step x) (step y) (a+1) := by
  intro i e
  rw [step,step,h (i-1) (by omega),h i (by omega),h (i+1) (by omega)]

theorem East.same (h : East x y a) :
    step x (a+1)=step y (a+1) ↔ x a=y a := by
  rw [step,step,h (a+1) (by omega),h (a+1+1) (by omega)]
  simp [localRule,Bool.xor_left_inj]

theorem East.flight (h : East x y a) (t : Nat) :
    East (run x t) (run y t) (a+t) ∧
      (run x t (a+t)=run y t (a+t) ↔ x a=y a) := by
  induction t with
  | zero => rw [Int.natCast_zero,Int.add_zero];exact ⟨h,Iff.rfl⟩
  | succ t ih =>
    rw [show a+↑(t+1:Nat)=a+t+1 by omega,run,run]
    exact ⟨ih.1.move,ih.1.same.trans ih.2⟩

def site (s : Nat) (u : Word) : Int := ↑s - ↑(readTime u)
def seen (u v : Word) (s : Nat) := run (seed (u++v)) s
variable {u : Word} {q : Bool} {n : Nat}
    (h : Prefix u q n)
include h

theorem Prefix.freedom (v w : Word) :
    East (seen u v (readTime u)) (seen u w (readTime u)) 0 := by
  obtain ⟨r,g,F⟩ := h.station
  obtain ⟨s,k,t⟩ := toggle g
  intro i e
  rw [seen,seen,readTime,run_add,run_add _ (20*u.length),(F _).eq,(F _).eq,
    machine,machine,shape,shape,(t _).eq,(t _).eq,cell,cell,build,build,
    if_neg (by omega),if_neg (by omega)]

theorem Prefix.ray (v w : Word) {s : Nat} (l : readTime u≤s) :
    East (seen u v s) (seen u w s) (site s u) ∧
      (seen u v s (site s u)=seen u w s (site s u) ↔ arg v=arg w) := by
  have g := (h.freedom v w).flight (s-readTime u)
  have a : 0+↑(s-readTime u : Nat)=site s u := by unfold site;omega
  unfold seen at g ⊢
  rw [a,←run_add,←run_add,Nat.add_sub_of_le l,
    (h.delivery v).2.2.1,(h.delivery w).2.2.1] at g
  exact g

end Rule30.ForwardLoom.Seam
