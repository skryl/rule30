import Rule30.CoarseFork

/-!
Transport a collision backwards through equal-length exteriors.
At each step a common physical prefix supplies every next action.
One may then cancel that prefix by surjectivity. This proves
invariance of a relation, not physical reachability of every word.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {g : Corner}

structure Stable (g : Corner) (m p : Nat) (d : Tape → α) : Prop where
  loc : Local m d
  pos : 0<p
  same : ∀ n z x y,d x=d y → d (motion g z (p*n) x)=d (motion g z (p*n) y)

def base (g : Corner) : Signal := (g.u,!g.v)

def phase (g : Corner) (d : Tape → α) : Nat → Tape → α
  | 0 => d
  | k+1 => fun x => phase g d k (act g (base g) x)

variable (r : Stable g m p d)
include r

theorem Stable.reversible (n : Nat) (z x y : Tape) :
    d (motion g z (p*n) x)=d (motion g z (p*n) y) ↔ d x=d y := by
  let f := motion g z (p*n)
  have rep (j : Nat) (u v : Tape) (e : d u=d v) : d (iterate f j u)=d (iterate f j v) := by
    induction j with
    | zero => exact e
    | succ j ih => exact r.same n z _ _ ih
  have back (u : Tape) : d (iterate f (2^m-1) (f u))=d u := by
    have a : Agree m (iterate f (2^m) u) u := (rules g z _).exponent _ _
    have pos : 0<2^m := Nat.pow_pos (by decide)
    rw [show 2^m=1+(2^m-1) by omega,iterate_add] at a
    exact r.loc a
  exact ⟨fun h => (back x).symm.trans ((rep _ _ _ h).trans (back y)),r.same n z x y⟩

omit r in
def Independent (g : Corner) (a : Tape → α) :=
  ∀s x y, a (act g s x)=a (act g s y) ↔
    a (act g (base g) x)=a (act g (base g) y)

omit r in
theorem remove (t k : Nat)
    (step : ∀z x y, phase g d k (motion g z (t+1) x)=phase g d k (motion g z (t+1) y)
      ↔ d x=d y) : Independent g (phase g d k) := by
  obtain ⟨z,h⟩ := fork g t
  have same (s : Signal) (x y : Tape) :
      phase g d k (act g s (motion g z t x))=phase g d k (act g s (motion g z t y))
        ↔ d x=d y := by
    obtain ⟨w,a,b⟩ := h s
    simpa only [motion,a,b] using step w x y
  intro s x y
  obtain ⟨u,rfl⟩ := onto g z t x
  obtain ⟨v,rfl⟩ := onto g z t y
  exact (same s u v).trans (same (base g) u v).symm

theorem Stable.suffix (n k t : Nat) (e : t+k=p*n) (z x y : Tape) :
    phase g d k (motion g z t x)=phase g d k (motion g z t y) ↔ d x=d y := by
  induction k generalizing t z x y with
  | zero =>
    rw [Nat.add_zero] at e
    subst t
    exact r.reversible n z x y
  | succ k ih =>
    have a : t+1+k=p*n := by omega
    have h := remove t k (ih _ a)
    simp only [phase]
    exact (h (key g z t) _ _).symm.trans (ih _ a z x y)

theorem Stable.independent (k : Nat) : Independent g (phase g d k) := by
  have l : k+1≤p*(k+1) := Nat.le_mul_of_pos_left _ r.pos
  let t := p*(k+1)-(k+1)
  have e : t+1+k=p*(k+1) := by unfold t;omega
  exact remove t k (r.suffix _ _ _ e)

end Rule30.Coarse
