import Rule30.CopperTwiceSim

/-! A generated head at the fourth command of 101, after two
real writes. The contact time is chosen from the program and
stride. The longer input has its fourth command strictly later.
The result is restricted to this source and two input words. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass
open Queue.Binary (Mark)
open Pad (detector)

variable (q : Setup) (b : Bool)

theorem decision :
    let c := sender q b
    let t := q.stride*epoch q.m
    let x := (encoding q).row (input b)
    c.tap 4+↑t=31 ∧ x (c.tap 4)=b ∧ run x t 31=(!b) ∧
    (Mark c [length q.m,0] 1 (c.row (epoch q.m)) ↔ b=true) ∧
    (detector.fires (run x (t+72)) ↔ b=true) ∧
    ∀ j<t+72, ¬detector.fires (run x j) := by
  dsimp only
  rw [installed]
  refine ⟨(location q b).1,(location q b).2.1,?_,?_,?_,?_⟩
  · rw [q.atLaunch,signal]
  · cases b
    · exact iff_of_false (rawMiss q).2.1 Bool.false_ne_true
    exact iff_of_true (firstMarked q).2.2.2.2.1 rfl
  · rw [q.atLaunch]
    cases b
    · exact iff_of_false (quietAll _ _) Bool.false_ne_true
    exact iff_of_true (firstReport q.wait).1 rfl
  rw [q.atLaunch]
  cases b
  · exact fun t _ => quietAll _ t
  exact (firstReport q.wait).2

theorem exactSignal :
    let x := (encoding q).row (input b)
    (detector.eventually x ↔ Halts CTS.next (target q.m).marked (first q.m (input b))) ∧
    (detector.eventually x ↔ Halts CTS.next CTS.halted (first q.m (input b))) ∧
    (detector.eventually x ↔ b=true) := by
  have z := ((simulation q).correct (begins q b)).symm
  obtain ⟨s,t⟩ := outcome q.m b
  exact ⟨z,(z.trans t).trans s.symm,z.trans t⟩

theorem never (t : Nat) :
    ¬detector.fires (run ((encoding q).row (input false)) t) := by
  rw [installed]
  exact quietAll _ _

theorem laterShort (k : Nat) : k<time (short k) true 3 := by
  rw [fourth,date,span]
  change k<period*(163+331*(13*k))+11
  unfold period
  omega

theorem laterUnit (k : Nat) : k<time (unit k) true 3 := by
  rw [fourth,date,span]
  change k<period*(2^(2*k)*(1+scale (53+k)))+11
  have h := Nat.lt_two_pow_self (n:=2*k)
  rw [Nat.mul_add (2^(2*k)),Nat.mul_one]
  unfold period
  omega

end Rule30.Copper.Twice
