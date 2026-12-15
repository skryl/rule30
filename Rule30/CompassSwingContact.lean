import Rule30.CompassSirenGate
import Rule30.ForwardTandem

/-!
The only lower-row contacts besides strict records are repeated
first returns of the blank interval above one retained ray. Every
test uses the current row. The ray is found by looking for a one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Swing
open ForwardTandem (Film Cursor Aligned blank clear)
open CTS (Program)
open Queue (panel)

def Beat (L : Film) (r : Int) (s t : Nat) :=
  s<t ∧ blank (L t) (r+1)=true ∧ ∀ u, s<u → u<t → blank (L u) (r+1)=false

inductive Count (L : Film) (r : Int) : Nat → Nat → Nat → Prop
  | stop {s} : Count L r 0 s s
  | more {s t u m} : Beat L r s t → Count L r m t u → Count L r (m+1) s u

variable {L : Film} {r : Int} {s t u m j : Nat} {p : Program} {a : Cursor}

theorem Beat.unique (h : Beat L r s t) (g : Beat L r s u) : t=u := by
  by_cases e : t<u
  · have := g.2.2 _ h.1 e
    rw [h.2.1] at this
    contradiction
  by_cases f : u<t
  · have := h.2.2 _ g.1 f
    rw [g.2.1] at this
    contradiction
  omega

theorem Count.unique (h : Count L r m s t) (g : Count L r m s u) : t=u := by
  induction h generalizing u with
  | stop => cases g;rfl
  | more a _ ih =>
    cases g with
    | more b c =>
      obtain rfl := a.unique b
      exact ih c

theorem Count.forward (h : Count L r m s t) : s+m≤t := by
  induction h with
  | stop => omega
  | more a _ ih => have := a.1;omega

theorem clearance (p : Program) (j t : Nat) :
    blank ((panel p).stream t) ((panel p).tap j+1)=true ↔ 2^j∣t := by
  let q := panel p
  have z := ((q.blank ..).mp ((q.reset t 0).mpr (by simp))).1
  rw [←(panel p).reset,(panel p).blank,clear]
  refine ⟨fun h => ⟨z,?_⟩,?_⟩
  · intro i lo hi
    exact h i (by omega) hi
  intro h i lo hi
  exact h.2 i (by omega) hi

theorem cycle (h : Aligned p L a (2^j)) (n : Nat) :
    Beat L a.ray (a.time+2^j*n) (a.time+2^j*(n+1)) := by
  have z : a.ray=(panel p).tap j := h.anchor (m:=0) (by simp)
  have d := Nat.two_pow_pos j
  refine ⟨by rw [Nat.mul_succ];omega,?_,?_⟩
  · rw [z,h.future,clearance]
    exact Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_mul_right ..)
  intro i lo hi
  rw [z,show i=a.time+(i-a.time) by omega,h.future,Bool.eq_false_iff,
    Ne,clearance]
  intro x
  obtain ⟨k,e⟩ := ((Nat.dvd_add_iff_right (Nat.dvd_refl (2^j))).mpr x)
  have f : n<k := Nat.lt_of_mul_lt_mul_left (by omega : 2^j*n<2^j*k)
  have g : k<n+1 := Nat.lt_of_mul_lt_mul_left (by omega : 2^j*k<2^j*(n+1))
  omega

theorem cycles (h : Aligned p L a (2^j)) (m : Nat) :
    Count L a.ray m a.time (a.time+2^j*m) := by
  have f : ∀ n, Count L a.ray m (a.time+2^j*n) (a.time+2^j*(n+m)) := by
    induction m with
    | zero => intro n;exact .stop
    | succ m ih =>
      intro n
      rw [show n+(m+1)=n+1+m by omega]
      exact .more (cycle h n) (ih _)
  simpa using f 0

theorem light (h : Aligned p L a (2^j)) (m : Nat) :
    L (a.time+2^j*m) a.ray=decide (m%2=0) := by
  rw [h.anchor (m:=0) (j:=j) (by simp),h.future,Nat.add_comm (2^j),
    ←Nat.mul_succ,(panel p).active,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

end Rule30.Rotor.Front.Pair.Compass.Swing
