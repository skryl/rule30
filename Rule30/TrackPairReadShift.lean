import Rule30.TrackPairReadStationResult
import Rule30.CopperGuardSuffixCover

/-! A finite-state reader receiving a constant stream after time n
has a decidable alarm by time n+m, where m is its state capacity.
This includes every fixed-width stencil on a right shift when
the ray of the rightmost tap goes to minus infinity on a blank tail. -/
namespace Rule30.TrackPairRead.Shift
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1700000

structure Machine (α : Type) (m : Nat) where
  init : Fin m
  step : Fin m → α → Fin m × Bool

variable {α : Type} {m : Nat} (d : Machine α m) (f : Nat → α)

def state : Nat → Fin m
  | 0 => d.init
  | t+1 => (d.step (state t) (f t)).1

def hit (t : Nat) := (d.step (state d f t) (f t)).2
def asks (n : Nat) := (List.range (n+m)).any (hit d f)

theorem repeatState (n : Nat) :
    ∃i j,n≤i ∧ i<j ∧ j≤n+m ∧ state d f i=state d f j := by
  apply Classical.byContradiction
  intro no
  have b : m+1≤m := by
    apply Triad.numbers (fun k => (state d f (n+k)).val) _ _
    · exact fun i _ => (state d f _).isLt
    intro i j l h e
    have g : state d f (n+i)=state d f (n+j) := Fin.ext e
    rcases Nat.lt_trichotomy i j with a|a|a
    · exact False.elim (no ⟨_,_,by omega,by omega,by omega,g⟩)
    · exact a
    exact False.elim (no ⟨_,_,by omega,by omega,by omega,g.symm⟩)
  omega

variable {n : Nat} {a : α}

theorem repeatHits (h : ∀t,n≤t → f t=a) :
    ∃i k,n≤i ∧ 0<k ∧ i+k≤n+m ∧ ∀t,i≤t → hit d f (t+k)=hit d f t := by
  obtain ⟨i,j,l,b,c,g⟩ := repeatState d f n
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt b)
  refine ⟨i,k,l,by omega,c,?_⟩
  have same (t : Nat) (u : i≤t) : state d f (t+k)=state d f t := by
    induction u with
    | refl => exact g.symm
    | @step t v ih =>
      have w : i≤t := v
      rw [Nat.succ_add,state,state,ih,h _ (by omega),h t (by omega)]
  intro t u
  rw [hit,hit,same _ u,h _ (by omega),h t (by omega)]

theorem answer (h : ∀t,n≤t → f t=a) :
    asks d f n=true ↔ ∃t,hit d f t=true := by
  simp only [asks,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨t,_,g⟩;exact ⟨t,g⟩
  obtain ⟨i,k,l,b,c,g⟩ := repeatHits d f h
  rintro ⟨t,r⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases z : t<n+m
    · exact ⟨t,z,r⟩
    apply ih (t-k) (by omega)
    rwa [←g _ (by omega),Nat.sub_add_cancel (by omega)]

end Rule30.TrackPairRead.Shift
