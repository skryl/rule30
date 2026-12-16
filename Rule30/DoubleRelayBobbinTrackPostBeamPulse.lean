import Rule30.DoubleRelayBobbinTrackPostBeamLatch

/-! One cumulative intervention trajectory for a five-appendant
Pulse program. The receiver uses a pair of neighboring sites fixed
through each public window. Its time and position do not involve
the head tap, head dates, or intervention schedule. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Beam
open HiddenTile.Ivy.Fifo (Word)
open Penta.Pulse (source input tick)
open Penta.Path (quantum)
set_option Elab.async false

def eligible (service : Nat → Bool) (i : Nat) :=
  (List.range (i+1)).any (fun j => decide (service j=true ∧ tick j=i))

def live (service : Nat → Bool) := ∀i,∃j,i≤j ∧ service j=true

variable (c : CTS.Program) (p : Two.CM.Table) (s : Two.CM.State) (service : Nat → Bool)

theorem admitted (i : Nat) : eligible service i=true ↔ ∃j,service j=true ∧ tick j=i := by
  simp only [eligible,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨j,_,a⟩;exact ⟨j,a⟩
  rintro ⟨j,e,rfl⟩
  exact ⟨j,Nat.lt_succ_of_le (Penta.Pulse.tick_bound j),e,rfl⟩

def board := experiment c source (input p s) (eligible service)

def listen (i d n : Nat) (y : Nat → Row) :=
  detected y (quantum c (input p s) (i+d)) d (budget source (input p s) (i+d)+n)

theorem has_high (l : live service) :
    (∃i,eligible service i=true ∧ Penta.Observer.bit c source (input p s) i=true)
      ↔ Two.CM.Terminates p s := by
  rw [←Penta.Pulse.observe_retry c p s (fun i => service i=true) l 0]
  constructor
  · rintro ⟨i,a,b⟩
    obtain ⟨j,z,rfl⟩ := (admitted service i).mp a
    exact ⟨j,Nat.zero_le _,z,b⟩
  rintro ⟨j,_,z,b⟩
  exact ⟨tick j,(admitted service _).mpr ⟨j,z,rfl⟩,b⟩

theorem recognizes (l : live service) (i d n : Nat)
    (e : listen c p s i d n (board c p s service)) : Two.CM.Terminates p s :=
  (has_high c p s service l).mp
    (sound c source (input p s) (eligible service) (i:=i+d)
      (k:=budget source (input p s) (i+d)+n) (d:=d) e)

theorem permanent (l : live service) :
    (∃i,∀j,j≥i → ∀d n,listen c p s j d n (board c p s service))
      ↔ Two.CM.Terminates p s := by
  constructor
  · rintro ⟨i,g⟩
    exact recognizes c p s service l i 0 0 (g i (Nat.le_refl _) 0 0)
  intro g
  obtain ⟨i,a⟩ := latched c source (input p s) (eligible service)
    ((has_high c p s service l).mpr g)
  refine ⟨i,fun j u d n => a (j+d) (by omega) d _ ?_ (Nat.le_add_right ..)⟩
  have := radius c (input p s) (j+d)
  omega

/-- Arbitrary additional losses of whole observation windows. -/
theorem retry (l : live service) (take : Nat → Prop) (cofinal : ∀i,∃j,i≤j ∧ take j)
    (distance copy : Nat → Nat) (cut : Nat) :
    (∃j,cut≤j ∧ take j ∧ listen c p s j (distance j) (copy j) (board c p s service))
      ↔ Two.CM.Terminates p s := by
  constructor
  · rintro ⟨j,_,_,h⟩;exact recognizes c p s service l _ _ _ h
  intro g
  obtain ⟨i,a⟩ := (permanent c p s service l).mpr g
  obtain ⟨j,b,t⟩ := cofinal (i+cut)
  exact ⟨j,by omega,t,a j (by omega) _ _⟩

theorem untouched (h : ¬Two.CM.Terminates p s) :
    board c p s service=run (Penta.Observer.row c (input p s)) := by
  apply clear_run
  intro i a
  obtain ⟨j,_,rfl⟩ := (admitted service i).mp a
  exact Bool.eq_false_iff.mpr (fun g => h ((Penta.Pulse.observe c p s).mp ⟨j,g⟩))

end Rule30.DoubleRelay.Bobbin.Track.Post.Beam
