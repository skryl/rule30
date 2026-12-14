import Rule30.WatchHeadCarry

/-!
The test of a launch row uses the same left-moving pair at every
time. The code 01 means continue. For the zero phase this continues
forever. Every positive phase has a first departure, and no uniform
deadline is possible.
-/
namespace Rule30.HeadContact

def Alarm (x : Row) (s : Int) (t : Nat) : Prop :=
  run x t (s-↑t-1)=true ∨ run x t (s-↑t)=false

def First (x : Row) (s : Int) (t : Nat) : Prop :=
  Alarm x s t ∧ ∀ u<t, ¬Alarm x s u

theorem Stops.first {x : Row} {s : Int} {k : Nat}
    (h : Stops x s k) (p : x s=true) : First x s (k/2) := by
  obtain ⟨a,b⟩ := h.contact p
  constructor
  · split at b
    · exact .inr b
    exact .inl b.1
  intro u hu
  obtain ⟨l,r⟩ := a u hu
  simp [Alarm,l,r]

theorem First.unique {x : Row} {s : Int} {t u : Nat}
    (h : First x s t) (a : First x s u) : t=u := by
  by_cases b : t<u
  · exact False.elim (a.2 t b h.1)
  by_cases c : u<t
  · exact False.elim (h.2 u c a.1)
  omega

namespace Train
variable (e : Train)

theorem silence (t : Nat) : ¬Alarm (e.phase 0) e.site t := by
  have a := e.start.after t
  rw [e.zero]
  simp [Alarm,a.1,a.2 _ (show e.site-↑t-1<e.site-↑t by omega)]

theorem contact (i m : Nat) :
    First (e.phase (2^i*(2*m+1))) e.site (e.distance i/2) :=
  (e.stop i m).first (e.pulse _)

theorem nonzero (n : Nat) : (∃ t, Alarm (e.phase n) e.site t) ↔ 0<n := by
  constructor
  · rintro ⟨t,h⟩
    cases n
    · exact False.elim (e.silence t h)
    omega
  intro a
  obtain ⟨i,m,rfl⟩ := Ruler.decompose n a
  exact ⟨_,(e.contact i m).1⟩

theorem unbounded (t : Nat) :
    ∃ n u, 0<n ∧ t<u ∧ First (e.phase n) e.site u := by
  let i := 2*t+1
  have h := e.contact i 0
  have b := (e.bounds i).1
  refine ⟨_,_,Nat.mul_pos (Nat.two_pow_pos _) (by decide),?_,h⟩
  unfold i at *
  omega

end Train
end Rule30.HeadContact
