import Rule30.CopperGuardLockInstall

/-!
A single startup tick preserves all complete windows and their
ordering. The parity of the first such event selects the verdict.
-/
namespace Rule30.Copper.GuardLock
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)

variable {p : Program} {x y : Row} {G F : Film} {s t u : Nat}

def Offset (G F : Film) (s : Nat) := ∀u,G (s+u)=F u

theorem baseOffset (h : run x s=y) : Offset (actual x) (actual y) s := by
  intro u
  rw [actual,run_add,h]
  rfl

theorem trialOffset (h : run x s=y) (k : Nat) (i : Int) :
    Offset (trial x (s+k) i) (trial y k i) s := by
  intro u
  rw [trial,trial,run_add,run_add,h]
  simp only [Nat.add_lt_add_iff_left,
    show s+u-(s+k)=u-k by omega]

theorem Offset.bell (h : Offset G F s) (l : span p≤u) :
    Bell p G (s+u) ↔ Bell p F u := by
  have r : 11≤u := by unfold span at l;omega
  simp only [Bell,Warm,l,show span p≤s+u by omega,true_and,
    show s+u-span p=s+(u-span p) by omega,show s+u-11=s+(u-11) by omega,Nat.add_assoc]
  simp only [show ∀v,G (s+v)=F v from h]

theorem Offset.fires (h : Offset G F s) (a : s≤1) (l : span p<t) (e : First p F t) :
    Verdict p G (s+t)=some (decide ((s+t)%2=0)) ∧ (Fires p G ↔ (s+t)%2=0) := by
  apply locked _ _ (by omega)
  refine ⟨(h.bell (Nat.le_of_lt l)).mpr e.1,?_⟩
  intro k b c
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show s≤k by omega)
  exact fun z => e.2 u (by omega) ((h.bell (by omega)).mp z)

theorem Offset.quiet (h : Offset G F s) (a : s≤1) (b : ∀t,¬Bell p F t) : ¬Fires p G := by
  rintro ⟨t,v⟩
  have d : Verdict p G t=none := by
    refine dark _ _ ?_
    intro k c _
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show s≤k by omega)
    exact fun z => b u ((h.bell (by omega)).mp z)
  rw [d] at v
  contradiction

end Rule30.Copper.GuardLock
