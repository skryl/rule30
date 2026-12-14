import Rule30.TransitDriftRoute

/-!
There is no persistent translating pattern even on just two adjacent
cells of any strictly sublight periodic walk. The period of the
pattern may differ from the period of the walk.
-/
namespace Rule30.Transit.Drift

def sides (x : Row) (r : Nat → Int) (t : Nat) :=
  (run x t (r t),run x t (r t+1))

def Periodic {α : Type} (f : Nat → α) (T m : Nat) :=
  ∀ t≥T, f (t+m)=f t

theorem Periodic.iterate {α : Type} {f : Nat → α} {T m t : Nat}
    (a : Periodic f T m) (h : T≤t) (k : Nat) : f (t+k*m)=f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,a _ (by omega),ih]

namespace Route
variable {r : Nat → Int} {p : Nat} {a d : Int} {x : Row} (h : Route r p d)
include h

theorem aperiodic (e : Center.Edge x a) (T : Nat) {m : Nat} (pos : 0<m) :
    ¬Periodic (sides x r) T m := by
  intro f
  have v : -(↑(m*p:Nat):Int)<m*d := by
    have u := Int.mul_pos (show (0:Int)<m by omega)
      (show 0<(p:Int)+d by have := h.east;omega)
    rw [Int.mul_add] at u
    rw [Int.natCast_mul];omega
  obtain ⟨t,g,z⟩ := h.mismatch e v T
  have u := f.iterate g p
  rw [Nat.mul_comm p,sides,sides,h.travel,show r t+m*d+1=r t+1+m*d by omega,
    Prod.mk.injEq] at u
  exact z ⟨u.1.symm,u.2.symm⟩

/-- A pattern that reproduces its internal phases at all ticks
would in particular make its left pair periodic. -/
theorem noGlider (e : Center.Edge x a) (T : Nat) {m : Nat} (pos : 0<m)
    (w : Nat → Int → Bool) (profile : ∀ t i, w (t+m) i=w t i) (j : Int)
    (follows : ∀ t≥T, ∀ i, j≤i → i≤j+1 → run x t (r t+i)=w t i) : False := by
  apply (h.shift j).aperiodic e T pos
  intro t u
  dsimp only [sides]
  rw [Int.add_assoc (r (t+m)) j,Int.add_assoc (r t) j,
    follows _ (by omega) _ (by omega) (by omega),
    follows _ (by omega) _ (by omega) (by omega),
    follows _ u _ (by omega) (by omega),
    follows _ u _ (by omega) (by omega),profile,profile]

end Route
end Rule30.Transit.Drift
