import Rule30.WatchHeadRearmVerdict

/-! Independently complement the one just written by the first
command. The edited orbit still has forty full enabled rounds and
never fires. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm.Trial
open Watched.Control (build)

private theorem complement (r : Watched.Control.Rail) (x i : Nat) :
    flip (build r x) (1+↑i)=build r (x ^^^ 2^i) := by
  funext j
  by_cases c : j≤0
  · rw [flip,trial,if_neg (by omega),build,build,if_pos c,if_pos c]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,j=1+↑k := ⟨(j-1).toNat,by omega⟩
  rw [flip,trial,Watched.Control.right,Watched.Control.right,Watched.Control.right,
    Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [show i=k by omega,decide_eq_true rfl,Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

def edited := flip (run (start guard [true]) 196) 212
def altered := walk (mode guard) 0 (fuel [true]) 196 ^^^ 2^211

theorem stillReady : Ready edited (mode guard) 196 := by
  apply ((armed guard [true]).all 196).change
  intro i h
  rw [edited,flip,trial,if_neg (by omega)]

theorem changed : edited=build (west (mode guard) 196) altered := by
  rw [edited,start,install,((armed guard [true]).ready.after 196).2,show (212:Int)=1+↑(211:Nat) by decide,
    complement]
  simp only [Nat.zero_add,altered,fuel]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem suppression : ¬detector.eventually edited := by
  have h := stillReady
  rw [changed] at h ⊢
  exact disabled (n:=50) (k:=804) h (by decide +kernel) (by decide)

theorem send (b : Bool) :
    detector.eventually (trial (run ((encode guard).row [true]) 196) 212 b) ↔ b=false := by
  rw [mounted]
  have e := (generated guard).2.2.2
  cases b
  · rw [←e,identity]
    exact ⟨fun _ => rfl,fun _ => ⟨780,by rw [←run_add];exact first.1⟩⟩
  have q : trial (run (start guard [true]) 196) 212 true=edited := by rw [edited,flip,e];rfl
  rw [q]
  exact ⟨fun f => False.elim (suppression f),fun f => False.elim (Bool.false_ne_true f.symm)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm.Trial
