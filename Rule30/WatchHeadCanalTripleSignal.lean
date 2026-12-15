import Rule30.WatchHeadCanalTripleClock

/-! Uniform dispatch for any positive phase-zero input. A one
only in phase one never raises the physical signal. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple

private def checkInput (a b c : Bool) :=
  if a || c then inspect sends 180 0 (fuel a b c)
  else inspect sleeps 182 0 (fuel a b c)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem verified : ∀ a b c : Bool, checkInput a b c=true := by decide +kernel

variable (n : Nat) (a b c : Bool)

theorem first (h : a=true ∨ c=true) (i : Nat) :
    First (board n a b c) (site n-41*↑i) (180+129*i) ∧
    Pulse (run (board n a b c) (180+129*i)) (site n-41*↑i) := by
  have e := verified a b c
  rw [checkInput,if_pos (by simpa using h : (a || c)=true)] at e
  exact deliver (signal e _).1 (signal e _).2 _

theorem negative : Off (board n false b false) (site n) :=
  silent (verified false b false) _

theorem decision : Watched.alarm.eventually (board n a b c) ↔ a=true ∨ c=true := by
  refine ⟨?_,fun h => ⟨_,(fires (first n a b c h n).1).1⟩⟩
  intro h
  cases a
  · cases c
    · exact False.elim (absent (negative n b) h)
    exact .inr rfl
  exact .inl rfl

private def ready (t z : Nat) := (t%13==4) && (z%8==3)
private theorem boot : ∀ a b c : Bool, inspect ready 4 0 (fuel a b c)=true :=
  by decide +kernel

theorem localArm : Probe.Armed (run (board n a b c) 4) (site n) := by
  obtain ⟨q,z,h,e⟩ := inspected (boot a b c) (site n)
  rw [ready,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  refine ⟨q.2,?_⟩
  intro i hi
  have l : z%2^3=3 := h.2
  rw [board,e,upper,←l,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem requestTime (h : a=true ∨ c=true) :
    let x := run (board (13*n) a b c) 4
    let k := 13+129*n
    (∀ i<k, Probe.testAt x 0 i=false) ∧ Probe.testAt x 0 k=true := by
  intro x k
  apply (Probe.signal (k:=k) (Common.arms n (localArm _ a b c))).mp
  have q := (first (13*n) a b c h (13*n)).1
  rw [site,Int.sub_self,show 180+129*(13*n)=4+(13*k+7) by unfold k;omega] at q
  exact ⟨by rw [←run_add];exact q.1,fun i l => by rw [←run_add];exact q.2 _ (by omega)⟩

theorem noRequest : ∀ i, Probe.testAt (run (board (13*n) false b false) 4) 0 i=false := by
  apply (Probe.quiet (Common.arms n (localArm _ false b false))).mp
  intro i
  have e := negative (13*n) b (13*n) (4+i)
  rwa [site,Int.sub_self,run_add] at e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
