import Rule30.TrackFrontTowerLock

namespace Rule30.TrackFront.Tower
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low)
open TrackHeartbeat (Beat Settles)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 420000

def Least (x : Row) (i : Int) (p : Nat) :=
  Closed x i p ∧ ∀q,q<p → ¬Closed x i q

variable {x : Row} {i j a : Int} {p q s t T : Nat}

theorem first {P : Nat → Prop} (h : ∃j,P j) : ∃j,P j ∧ ∀i,i<j → ¬P i := by
  obtain ⟨j,p⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases b : ∃i,i<j ∧ P i
    · obtain ⟨i,l,q⟩ := b
      exact ih i l q
    exact ⟨_,p,fun i l q => b ⟨_,l,q⟩⟩

theorem divides (u : Least x i p) (g : Closed x j q) (d : i≤j) : p∣q := by
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.eq_zero_of_not_pos
  intro y
  obtain ⟨⟨hp,t,f⟩,l⟩ := u
  obtain ⟨_,s,b⟩ := g
  apply l _ (Nat.mod_lt q hp)
  refine ⟨y,max s t,?_⟩
  intro r e n v
  have m := (f r e).times (q/p) (n+q%p) (by omega)
  rw [Nat.add_assoc,Nat.mod_add_div,b r (by omega) n (by omega)] at m
  exact m.symm

theorem size (h : Quiet x a) (v : Closed x i p) :
    i-a+143≤↑(Period.room p).1 := by
  obtain ⟨l,T,e⟩ := v
  have r (j : Int) (u : j≤i) : Period.Repeats (run x T) j p := by
    intro t
    rw [←run_add,←run_add,←Nat.add_assoc,e j u (T+t) (by omega)]
  have d := Period.eventual h.1 h.2 l (r (i-1) (by omega)) (r (i-1+1) (by omega))
  omega

theorem jump (h : Quiet x a) (g : Complete x) (d : Least x i p) :
    ∃j q,i<j ∧ Least x j q ∧ p∣q ∧ 2*p≤q := by
  let j := max (i+1) (a+↑(Period.room p).1)
  obtain ⟨q,c⟩ : ∃q,Least x j q := first (g j)
  have l : i<j := by unfold j;omega
  have b := divides d c.1 (by omega)
  have v : p<q := by
    apply Nat.lt_of_not_ge
    intro u
    have f := size h c.1
    have y := Period.mono u
    unfold j at f
    omega
  refine ⟨j,q,l,c,b,?_⟩
  have := Nat.le_of_dvd (show 0<q-p by omega) (Nat.dvd_sub b (Nat.dvd_refl p))
  omega

end Rule30.TrackFront.Tower
