import Rule30.CompassBellBridgeBase

/-!
Adding one zero to the guard either leaves the period alone or
doubles it. The leading one at the far end of the expanding patch
forces the exact periods to become arbitrarily large.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
open Ruler (frame)
open Transit.Stride (Repeat)

variable {t d p : Nat}

theorem Clear.prefix (h : Clear t d) {n : Nat} (le : n≤d) : Clear t n :=
  ⟨fun i lo hi => h.1 i (by omega) hi,h.2⟩

theorem closed (l : 12≤d) : Clear t d ↔ Repeat seed t (-↑d) := by
  constructor
  · intro h i lo
    by_cases hi : i<0
    · exact (h.1 i lo hi).trans (edge.2 i hi).symm
    obtain ⟨q,e⟩ := (phase t).mp (h.prefix l)
    rw [e]
    exact reset.multiple q i (by omega)
  intro h
  exact ⟨fun i lo hi => (h i lo).trans (edge.2 i hi),
    (h _ (by omega)).trans edge.1⟩

def Period (d p : Nat) := ∀ t, Clear t d ↔ p ∣ t

theorem Period.more (l : 12≤d) (h : Period d p) :
    Period (d+1) p ∨ Period (d+1) (2*p) := by
  have q : Repeat seed p (-↑d) := (closed l).mp ((h p).mpr (Nat.dvd_refl p))
  by_cases a : Repeat seed p (-↑(d+1:Nat))
  · left
    intro t
    constructor
    · exact fun hit => (h _).mp (hit.prefix (by omega))
    rintro ⟨u,rfl⟩
    exact (closed (by omega)).mpr (a.multiple u)
  right
  have b : Repeat seed (2*p) (-↑(d+1:Nat)) := by
    rw [Nat.two_mul,show -(↑(d+1:Nat):Int)= -↑d-1 by omega]
    exact q.twice
  intro t
  constructor
  · intro hit
    obtain ⟨u,e⟩ := (h _).mp (hit.prefix (by omega))
    by_cases even : u%2=0
    · refine ⟨u/2,?_⟩
      rw [e,Nat.mul_comm 2,Nat.mul_assoc,show 2*(u/2)=u by omega]
    apply False.elim
    apply a
    intro i lo
    have m := (closed (by omega : 12≤d+1)).mp hit i lo
    rw [e,show u=1+2*(u/2) by omega,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,
      Nat.mul_comm p 2,(b.multiple _).later _ _ lo] at m
    exact m
  rintro ⟨u,rfl⟩
  exact (closed (by omega)).mpr (b.multiple u)

theorem Clear.bound (h : Clear t d) (positive : 0<t) : d<2*t := by
  by_cases e : d<2*t
  · exact e
  have z := h.1 (-2*↑t) (by omega) (by omega)
  rw [frame,show -2*(t:Int)+↑t=(0:Int)-↑t by omega,(edge.after t).1] at z
  contradiction

theorem Period.next (l : 12≤d) (positive : 0<p) (h : Period d p) :
    ∃ m, d<m ∧ m≤2*p ∧ Period m (2*p) := by
  suffices grow : ∀ n k, 12≤n → n+k=2*p → Period n p →
      ∃ m, n<m ∧ m≤2*p ∧ Period m (2*p) by
    have b := ((h p).mpr (Nat.dvd_refl p)).bound positive
    exact grow d (2*p-d) l (by omega) h
  intro n k
  induction k generalizing n with
  | zero =>
    intro _ e h
    have b := ((h p).mpr (Nat.dvd_refl p)).bound positive
    omega
  | succ k ih =>
    intro large e h
    rcases h.more large with a|a
    · obtain ⟨m,lo,v⟩ := ih (n+1) (by omega) (by omega) a
      exact ⟨m,by omega,v⟩
    exact ⟨n+1,by omega,by omega,a⟩

theorem every_period (k : Nat) : ∃ d, 12≤d ∧ d≤2*(416*2^k) ∧ Period d (416*2^k) := by
  induction k with
  | zero => exact ⟨12,by decide,by decide,phase⟩
  | succ k ih =>
    obtain ⟨d,l,_,h⟩ := ih
    obtain ⟨m,lo,hi,a⟩ := h.next l (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    rw [show 416*2^(k+1)=2*(416*2^k) by rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm (416*2^k) 2]]
    exact ⟨m,by omega,by omega,a⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
