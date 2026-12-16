import Rule30.TrackChimeCrossbarPins

namespace Rule30.TrackChime.Crossbar
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Spindle (P)
open Weave (Machine State)

/-! A station inspects a single column at all ticks, keeping
12 samples. The first possible completion moves arbitrarily late
with distance. All three negative branches stay 137-periodic. -/

open Steer.Motor.Signal (matchAt heard delay arrives plateQuiet)
variable (m r : Nat) (a b : Bool)

theorem escape (h : (a&&b)=false) :
    Steer.Present (run (install m r a b) 11) (↑(J r)+1) true := by
  have u := (ready m r a b).chosen
  rw [chosen,h] at u
  have f := after m r a b
  rw [show (↑(J r):Int)+31=↑(J r)+1+↑(30:Nat) by omega] at f
  exact ⟨u.rail,u.word.append f⟩

theorem clear (t : Nat) (l : t<J r) :
    run (install m r a b) t 0=run (Steer.wall 0) t 0 := by
  apply light_cone
  intro i _ u
  rw [lower _ _ _ _ _ (by omega),Steer.wall,Int.sub_zero]

theorem later (t : Nat) (h : matchAt (install m r a b) t) : J r≤t+11 := by
  apply Classical.byContradiction
  intro l
  apply plateQuiet 0 t
  unfold matchAt at *
  rwa [clear _ _ _ _ _ (by omega),clear _ _ _ _ _ (by omega),
    clear _ _ _ _ _ (by omega)] at h

theorem quiet (h : (a&&b)=false) (t : Nat) :
    run (install m r a b) t 0=run (Steer.wall 0) t 0 := by
  have := modulus r
  by_cases early : t<11
  · exact clear _ _ _ _ _ (by omega)
  let k := (t-11)/11
  let z := (t-11)%11
  have e : t=11+11*k+z ∧ z<11 := by unfold z k;omega
  have q := (escape m r a b h).repeat k
  change Steer.Present (run (run (install m r a b) 11) (11*k)) (↑(J r)+1+1*↑k) true at q
  rw [e.1,run_add,run_add,q.shield _ _ (by omega),Steer.run_wall]
  unfold Steer.wall Steer.base
  congr 2;omega

theorem silent (h : (a&&b)=false) : ¬heard (install m r a b) := by
  rintro ⟨t,e⟩
  apply plateQuiet 0 t
  unfold matchAt at *
  simpa only [quiet m r a b h] using e

def deadline (r : Nat) := 201+65*((J r-14)/19)

theorem report (h : (a&&b)=true) :
    ∃t,matchAt (install m r a b) t ∧ J r≤t+11 ∧ t+11≤deadline r := by
  have := modulus r
  suffices ∃t,matchAt (install m r a b) t ∧ t+11≤deadline r by
    obtain ⟨t,q,u⟩ := this
    exact ⟨t,q,later _ _ _ _ _ q,u⟩
  unfold deadline
  rcases (ready m r a b).turn ((chosen m a b).trans h) with p|p
  · obtain ⟨t,l,q⟩ := arrives p (by omega)
    exact ⟨142+t,(Steer.Motor.Signal.delay _ _).mpr q,by omega⟩
  obtain ⟨t,l,q⟩ := arrives p (by omega)
  exact ⟨153+t,(Steer.Motor.Signal.delay _ _).mpr q,by omega⟩

theorem exactSignal : heard (install m r a b) ↔ (a&&b)=true := by
  cases h : a&&b
  · exact iff_of_false (silent _ _ _ _ h) (by decide)
  obtain ⟨t,q,_⟩ := report m r a b h
  exact iff_of_true ⟨t,q⟩ rfl

theorem physical : heard (install m r a b) ↔ ∃j,Triple (Latch.initial P (input m a b)) j :=
  (exactSignal m r a b).trans (source m a b).explicit.symm

theorem agreement : heard (install m r a b) ↔
    ∃i,(mount m r a b).bit i=true ∧ (mount m r a b).bit (i+10)=true ∧
       (mount m r a b).bit (i+20)=true :=
  (exactSignal m r a b).trans ((mount m r a b).answer (source m a b)).symm

end Rule30.TrackChime.Crossbar
