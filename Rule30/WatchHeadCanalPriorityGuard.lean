import Rule30.WatchHeadCanalPrioritySignal

/-! Every tick is covered. At station zero the recurring guard
runs for 22 or 44 rejections before acceptance, plus another
129 per block of thirteen stations, or forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority
open Probe

private def ready (t z : Nat) := (t%13==4) && (z%8==3)
private theorem boot : ∀ a b : Bool, inspect ready 4 0 (fuel (tape a b))=true :=
  by decide +kernel

variable (n : Nat) (a b : Bool)

theorem localArm : Armed (run (board n a b) 4) (site n) := by
  obtain ⟨q,z,h,e⟩ := inspected (boot a b) (site n)
  rw [ready,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  refine ⟨q.2,?_⟩
  intro i hi
  have l : z%2^3=3 := h.2
  rw [board,e,upper,←l,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

def misses (a : Bool) := if a then 22 else 44

theorem requestTime (h : a=true ∨ b=true) :
    let x := run (board (13*n) a b) 4
    let k := misses a+129*n
    (∀ i<k, testAt x 0 i=false) ∧ testAt x 0 k=true := by
  intro x k
  apply (Probe.signal (k:=k) (Common.arms n (localArm _ a b))).mp
  have q := first (13*n) a b h (13*n)
  have v : 54+delay a+129*(13*n)=4+(13*k+7) := by
    unfold k delay misses
    split <;> omega
  rw [site,Int.sub_self,v] at q
  exact ⟨by rw [←run_add];exact q.1,fun i l => by rw [←run_add];exact q.2 _ (by omega)⟩

theorem noRequest : ∀ i, testAt (run (board (13*n) false false) 4) 0 i=false := by
  apply (Probe.quiet (Common.arms n (localArm _ false false))).mp
  intro i
  have e := negative (13*n) (13*n) (4+i)
  rwa [site,Int.sub_self,run_add] at e

theorem repeated (m : Nat) (h : m≤misses a+129*n) :
    Armed (run (board (13*n) a b) (4+13*m)) 0 := by
  rw [run_add]
  apply (Probe.ready (k:=m) (Common.arms n (localArm _ _ _)) _).1
  intro i l
  by_cases f : a=true ∨ b=true
  · exact (requestTime n a b f).1 i (by omega)
  simp at f
  rw [f.1,f.2]
  exact noRequest n i

theorem priority :
    let x := (code n).row (tape a b)
    (a=true → Watched.Control.First x (297+129*n)) ∧
    (a=false → b=true → Watched.Control.First x (583+129*n)) ∧
    (a=false → b=false → ¬Watched.alarm.eventually x) := by
  rw [placed]
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact fires (first n true b (.inl rfl) n)
  · rintro rfl rfl
    exact fires (first n false true (.inr rfl) n)
  rintro rfl rfl
  exact absent (negative n)

theorem resetFirst (v : Bool) :
    trial (board n a b) (site n+60) v=board n (!v) b := by
  have h := identity (board n a b) (site n+60)
  rw [(pin n a b).1] at h
  cases a <;> cases v
  · rw [Bool.not_false,earlier,flip,(pin n false b).1]
    rfl
  · exact h
  · exact h
  rw [Bool.not_true,earlier,flip]
  funext i
  by_cases q : i=site n+60
  · subst i
    rw [trial,if_pos rfl,(pin n false b).1]
    rfl
  simp [trial,q]

theorem twoProbes (u v : Bool) :
    let y := trial (board n a b) (site n+60) u
    Watched.alarm.eventually (trial (run y 54) (site n+103) v) ↔
      u=false ∨ (b=true ∧ v=true) := by
  rw [resetFirst]
  simpa only [after,Bool.not_eq_true'] using trialVerdict n (!u) b v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority
