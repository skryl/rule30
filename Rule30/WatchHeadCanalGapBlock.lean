import Rule30.WatchHeadCanalGapPath

/-! Exact all-time behavior of a finite reading interval, for
arbitrary data. Positions one through n are all active. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
open Watched.Control (Rail pairs shove)

variable {x : Row} {n k : Nat}

theorem never (p : Origin x n) (z : Blank x n) :
    ¬Watched.alarm.eventually x := by
  obtain ⟨a,b,_,_⟩ := travels (d:=n) p z (by omega) (by omega)
  rw [Nat.sub_self] at b
  rintro ⟨t,f⟩
  by_cases l : t<n
  · exact a t l f
  apply b.closed
  exact ⟨t-n,by rw [←run_add,show n+(t-n)=t by omega];exact f⟩

theorem inspectOne (p : Origin x n) (z : Blank x k) (l : k<n) :
    Compare.Clear x k ∧ run x k 0=false ∧ run x k 1=x (1+↑k) := by
  obtain ⟨a,b,_,e⟩ := travels (d:=k) p z (by omega) (by omega)
  rw [show n-k=n-(k+1)+1 by omega] at b
  rw [Nat.sub_self,Int.natCast_zero,Int.add_zero] at e
  exact ⟨a,b.low,e⟩

theorem untouched (p : Origin x n) (e : Compare.Clear x k) (l : k≤n) :
    Blank x k := by
  induction k with
  | zero => intro i a b;omega
  | succ k ih =>
    have h := ih (fun i r => e i (by omega)) (by omega)
    intro i a b
    by_cases f : i≤↑k
    · exact h i a f
    rw [show i=1+↑k by omega]
    cases g : x (1+↑k) with
    | false => rfl
    | true => exact (e k (by omega) (pulse p h (by omega) g).1).elim

theorem answer (p : Origin x n) : Watched.alarm.eventually x ↔ ¬Blank x n := by
  constructor
  · exact fun h z => never p z h
  intro a
  exact Classical.byContradiction fun e =>
    a (untouched p (fun i _ f => e ⟨_,f⟩) (Nat.le_refl _))

theorem first (p : Origin x n) :
    Watched.Control.First x k ↔ k<n ∧ Blank x k ∧ x (1+↑k)=true := by
  refine ⟨fun h => ?_,fun ⟨l,z,f⟩ => pulse p z l f⟩
  have l : k<n := by
    by_cases a : k<n
    · exact a
    have z := untouched (k:=n) p (fun i r => h.2 _ (by omega)) (Nat.le_refl _)
    exact (never p z ⟨k,h.1⟩).elim
  have z := untouched p h.2 (by omega)
  exact ⟨l,z,(inspectOne p z l).2.2.symm.trans (((atZero _).mp h.1).2)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
