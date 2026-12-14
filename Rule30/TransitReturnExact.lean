import Rule30.TransitReturnTable

/-!
The classification of return tables with a prescribed controller.
The action may be any controlled word of zero clock residue. A physical
orbit obeys the necessary conditions as well. The existence direction
selects a word and does not supply an autonomous exterior for it.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic Codes

variable {n m : Nat} {f g : Transform}

theorem clear_iff (t : Unitriangular f) : Profile .clear n f ↔ Flat n f :=
  ⟨fun h => h.flat,fun h => ⟨t,h,fun _ _ e => False.elim e⟩⟩

theorem flat_word (w : Transit.Word) (z : w.length % 2^n = 0) :
    Profile .clear n (scan w) :=
  (clear_iff (packet _)).mpr ((flat_iff (packet _)).mpr
    ((classification (packet _)).mpr ⟨w,by rwa [Nat.zero_mod],Same.refl _ _⟩))

theorem status_same (e : Same n f g) (u : Unitriangular f) (x : Tape) :
    status .clear (tap f x) n = status .clear (tap g x) n := by
  rw [status_clear,status_clear,report_same (e.taps u x)]

/-- Fix all n-cell transitions of f. Read m more cells once per complete
cycle starting at x, requiring the same transforming word for all register
values and all numbers of cycles. -/
def Realizes (n m : Nat) (f : Transform) (x : Tape) (g : Transform) : Prop :=
  ∃ w : Transit.Word, w.length % 2^(n+m) = 0 ∧ Same n (scan w) f ∧
    ∀ y k, Agree (n+m) (iterate (scan w) (period f x n * k) (join n x y))
      (join n x (iterate g k y))

theorem realize_return (t : Unitriangular f) (h : Flat n f) (x : Tape)
    (u : Profile (status .clear (tap f x) n) m g) : Realizes n m f x g := by
  obtain ⟨a,p,e,r⟩ := extend_return ((clear_iff t).mpr h) x u
  obtain ⟨w,z,v⟩ := (classification p.tri).mp ((flat_iff p.tri).mp p.flat)
  have same : Same (n+m) (scan w) a := v
  have controller : Same n (scan w) f :=
    fun b i lt => (v b i (by omega)).trans (e b i lt)
  refine ⟨w,by simpa using z,controller,fun y k => ?_⟩
  have left := flat_word w (show w.length % 2^(n+m) = 0 by simpa using z)
  have q := (same.descend p.tri x).trans r
  rw [← controller.period (packet _) x (Nat.le_refl _),cycle (packet _)]
  apply split.mpr
  refine ⟨fun i lt => (head _ _ _ i lt).trans (head _ _ _ i lt).symm,?_⟩
  rw [tail,tail]
  exact q.iter (left.descend x).tri y k

theorem require_profile (t : Unitriangular g) (x : Tape)
    (u : Realizes n m f x g) : Profile (status .clear (tap f x) n) m g := by
  obtain ⟨w,z,v,r⟩ := u
  have h := (flat_word w z).descend (n:=n) (m:=m) x
  rw [← status_same v (packet _) x]
  apply h.copy t
  intro y
  have q := r y 1
  rw [← v.period (packet _) x (Nat.le_refl _),cycle (packet _)] at q
  have e := (split.mp q).2
  rw [tail,tail] at e
  exact e

/-- The complete test at zero clock residue. -/
theorem return_iff (t : Unitriangular f) (h : Flat n f) (x : Tape) (r : Unitriangular g) :
    Realizes n m f x g ↔ Profile (report (tap f x) n).phase m g := by
  rw [← status_clear]
  exact ⟨require_profile r x,realize_return t h x⟩

end Rule30.Controlled.Exact.Lift
