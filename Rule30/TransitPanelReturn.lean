import Rule30.TransitPanelSense

/-!
A return on the strict upper suffix gives a return on the next four
cells after sixteen periods. For each visit we calculate a physical
four-site map that reads any requested function of the original data.
No coefficients depend on those data.
-/
namespace Rule30.Transit.Panel
open Ruler Packed

def Matches (x y : Row) (j : Int) := ∀ k>j, x k=y k

variable {x y z : Row} {j : Int} {p r : Nat}

theorem Matches.refl (x : Row) (j : Int) : Matches x x j := fun _ _ => rfl

theorem Matches.swap (h : Matches x y j) : Matches y x j := fun _ u => (h _ u).symm

theorem Matches.join (h : Matches x y j) (q : Matches y z j) : Matches x z j :=
  fun _ u => (h _ u).trans (q _ u)

theorem Matches.time (h : Matches x y j) (t : Nat) :
    Matches (frame x t) (frame y t) j :=
  fun _ u => same (a:=j+1) (fun _ v => h _ (by omega)) t _ (by omega)

theorem Matches.twice (h : Matches (frame x p) x j) :
    Matches (frame x (p+p)) x (j-1) := by
  rw [add]
  by_cases eq : frame x p j=x j
  · have u : Matches (frame x p) x (j-1) := by
      intro k lt
      rcases (show j=k ∨ j<k by omega) with v|v
      · rwa [← v]
      exact h _ v
    exact (u.time p).join u
  have a := front (j:=j) (show Rightmost (frame x p) x j from ⟨eq,h⟩) p
  intro k lt
  rcases (show j=k ∨ j<k by omega) with v|v
  · rw [← v]
    exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ a.1 eq
  exact (a.2 _ v).trans (h _ v)

theorem Matches.times (h : Matches (frame x p) x j) (n : Nat) :
    Matches (frame x (p*n)) x j := by
  induction n with
  | zero => rw [Nat.mul_zero,origin];exact .refl _ _
  | succ n ih =>
    rw [Nat.mul_succ,add]
    exact (ih.time p).join h

theorem Matches.full (h : Matches (frame x p) x j) :
    Matches (frame x (p*16)) x (j-4) := by
  have u := h.twice.twice.twice.twice
  rw [show j-1-1-1-1=j-4 by omega,
    show p+p+(p+p)+(p+p+(p+p))+(p+p+(p+p)+(p+p+(p+p)))=p*16 by omega] at u
  exact u

theorem Matches.cells (h : Matches x y (j-4)) :
    Panel.cells x j=Panel.cells y j := by
  rw [Panel.cells,Panel.cells,h _ (show j>j-4 by omega),h _ (show j-1>j-4 by omega),
    h _ (show j-2>j-4 by omega),h _ (show j-3>j-4 by omega)]

theorem Driven.copy (h : Driven x j r) (q : Matches y x j) : Driven y j r :=
  ⟨h.1,fun t u => ⟨((q.time t) _ (by omega)).trans (h.2 t u).1,
     ((q.time t) _ (by omega)).trans (h.2 t u).2⟩⟩

def Code.prior (q : Code) (x : Row) (j : Int) : Nat → Code
  | 0 => q
  | n+1 => (q.prior (frame x 1) j n).before (x (j+1)) (x (j+2))

theorem Code.back (q : Code) (m : Matches y x j) (t : Nat) :
    (q.prior x j t).act (cells y j)=q.act (cells (frame y t) j) := by
  induction t generalizing x y with
  | zero => rw [prior,origin]
  | succ t ih =>
    rw [prior,Code.precomposed,← m _ (show j+1>j by omega),← m _ (show j+2>j by omega),
      ← tick,ih (m.time 1),← add,Nat.add_comm 1]

structure Port where
  x : Row
  j : Int
  r : Nat
  p : Nat
  driven : Driven x j r
  returns : Matches (frame x p) x j
  enough : ticks≤p

namespace Port
variable (s : Port)

def Ready (y : Row) := Matches y s.x s.j
def shift (y : Row) (n : Nat) := frame y (s.p*n)

theorem ready : s.Ready s.x := .refl _ _

variable {s}

theorem Ready.returns (h : s.Ready y) (n : Nat) : s.Ready (s.shift y n) :=
  (Matches.time h _).join (s.returns.times n)

theorem Ready.period (h : s.Ready y) : Matches (frame y s.p) y s.j :=
  ((Matches.time h _).join s.returns).join (Matches.swap h)

theorem Ready.incoming (h : s.Ready y) (n : Nat) :
    Driven (s.shift y n) s.j s.r := s.driven.copy (h.returns n)

variable (s)

def calibrate (g : Gate) (n : Nat) : Code :=
  g.code.prior s.x s.j (s.p*(16-n%16))

theorem sixteen (g : Gate) (n : Nat) : s.calibrate g (n+16)=s.calibrate g n := by
  simp [calibrate]

variable {s}

theorem Ready.calibrated (h : s.Ready y) (g : Gate) (n : Nat) :
    (s.calibrate g n).act (cells (s.shift y n) s.j)=g.act (read y s.j) := by
  rw [calibrate,Code.back _ (h.returns n),shift,← add,← Nat.mul_add,
    show n+(16-n%16)=16*(n/16+1) by omega,← Nat.mul_assoc,
    (h.period.full.times (n/16+1)).cells,Gate.code_act]
  rfl

end Port
end Rule30.Transit.Panel
