import Rule30.ForwardLoomThreshold

/-!
The countdown is recoverable from a single physical row. Each miss
leaves a new live row, carrying the updated upper word as well as
the new gap. The first-arrival law uses samples of the merged orbit.
-/
namespace Rule30.ForwardLoom.Valve
open Rotor.Front.Pair.Compass.Queue.Flare

def Live (y : Row) (n d : Nat) :=
  ∃ x, Armed x (site (n+1)) ∧ aligned (n+1) d ∧ y=join x d

def Gap (y : Row) (n d : Nat) :=
  y (ray d)≠bit (47+(ray d-site (n+1))) ∧
  ∀ i, ray d<i → i<site (n+1) → y i=bit (47+(i-site (n+1)))

variable {x y : Row} {n d e t k : Nat}

theorem Live.gap (h : Live y n d) : Gap y n d := by
  obtain ⟨x,u,a,rfl⟩ := h
  constructor
  · rw [join,if_pos (by omega),←same (i:=12-39*↑d+ray d)
      (by unfold aligned at a;dsimp [site];omega)]
    exact lead d
  intro i lo hi
  rw [join,if_neg (by omega),u.1 _ hi]

theorem Gap.unique (h : Gap y n d) (g : Gap y n e) : d=e := by
  rcases Nat.lt_trichotomy d e with b|b|b
  · exact False.elim (h.1 (g.2 _ (by dsimp [ray];omega) (by dsimp [ray,site];omega)))
  · exact b
  exact False.elim (g.1 (h.2 _ (by dsimp [ray];omega) (by dsimp [ray,site];omega)))

theorem sampled (x : Row) (n : Nat) (a : 11*k+11≤d) :
    low (join x d) (site (n+1)) k ↔ low x (site (n+1)) k := by
  rw [low,low,above _ _ _ _ (by dsimp [ray,site];omega),
    above _ _ _ _ (by dsimp [ray,site];omega)]

theorem Live.heard (h : Live y n d) :
    probe.eventually y ↔ ∃ j, low y (site (n+1)) j ∧ 11*j+11+flightTime n<d := by
  obtain ⟨x,u,a,rfl⟩ := h
  rw [Valve.heard u a]
  constructor
  · rintro ⟨j,r,b⟩
    exact ⟨j,(sampled _ _ (by omega)).mpr r,b⟩
  rintro ⟨j,r,b⟩
  exact ⟨j,(sampled _ _ (by omega)).mp r,b⟩

theorem Live.time (h : Live y n d) (t : Nat) :
    At y t ↔ ∃ j, firstLow y (site (n+1)) j ∧ t=11*j+11+flightTime n ∧ t<d := by
  obtain ⟨x,u,a,rfl⟩ := h
  rw [threshold u a]
  constructor
  · rintro ⟨j,r,f,b⟩
    exact ⟨j,⟨(sampled _ _ (by omega)).mpr r.1,
      fun i hi z => r.2 i hi ((sampled _ _ (by omega)).mp z)⟩,f,b⟩
  rintro ⟨j,r,f,b⟩
  exact ⟨j,⟨(sampled _ _ (by omega)).mp r.1,
    fun i hi z => r.2 i hi ((sampled _ _ (by omega)).mpr z)⟩,f,b⟩

theorem Live.send (h : Live y n d) (g : low y (site (n+1)) 0) :
    (probe.eventually y ↔ 11+flightTime n<d) ∧
    (11+flightTime n<d → At y (11+flightTime n)) := by
  refine ⟨⟨?_,fun b => h.heard.mpr ⟨0,g,b⟩⟩,?_⟩
  · intro a
    obtain ⟨j,_,b⟩ := h.heard.mp a
    omega
  exact fun b => (h.time _).mpr ⟨0,⟨g,fun i hi => False.elim (by omega)⟩,rfl,b⟩

theorem Live.miss (h : Live y n d) (b : 11≤d) (g : ¬low y (site (n+1)) 0) :
    Live (run y 11) n (d-11) ∧ ∀ s<11, ¬probe.fires (run y s) := by
  obtain ⟨x,u,a,rfl⟩ := h
  have z := Valve.miss u (by omega) a b (fun r => g ((sampled _ _ b).mpr r))
  refine ⟨⟨_,z.1,z.2.1,z.2.2.1⟩,?_⟩
  intro s hs
  apply noEarly (raise u) a (by omega)
  intro t ht
  apply (raise u).quiet
  intro j hj
  rw [show j=0 by omega]
  exact fun r => r (raise u).2

theorem Live.again (h : Live y n d) (b : 11*k≤d)
    (g : ∀ j<k, ¬low y (site (n+1)) j) :
    Live (run y (11*k)) n (d-11*k) ∧ ∀ s<11*k, ¬probe.fires (run y s) := by
  induction k with
  | zero => exact ⟨h,fun i hi => False.elim (by omega)⟩
  | succ k ih =>
    have z := ih (by omega) (fun j hj => g _ (by omega))
    have r := g k (by omega)
    rw [low,run_add,run_add] at r
    have q := z.1.miss (by omega) r
    rw [Nat.mul_succ,run_add,←Nat.sub_sub]
    refine ⟨q.1,?_⟩
    intro i hi
    by_cases w : i<11*k
    · exact z.2 _ w
    rw [show i=11*k+(i-11*k) by omega,run_add]
    exact q.2 _ (by omega)

end Rule30.ForwardLoom.Valve
