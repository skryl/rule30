import Rule30.WatchHeadCanalVerdict

/-! A comparison changes only the tap cell at the generated write.
The comparison then enters permanent silence, at every separation.
The unmodified sender launches an ordinary unbounded packet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

theorem complement (b : Int) (t z i : Nat) :
    flip (lay b t z) (b+1+↑i)=lay b t (z ^^^ 2^i) := by
  funext j
  by_cases c : j≤b
  · rw [flip,trial,if_neg (by omega),lay,lay,if_pos c,if_pos c]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,j=b+1+↑k := ⟨(j-b-1).toNat,by omega⟩
  rw [flip,trial,upper,upper,upper,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [show i=k by omega,decide_eq_true rfl,Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

def edited (n : Nat) := flip (run (board n [true]) 196) (site n+248)
private def altered (t z : Nat) := inspect sleeps 948 t (z ^^^ 2^247)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem changed : inspect altered 196 0 (fuel [true])=true := by decide +kernel

theorem suppression (n : Nat) : Off (edited n) (site n) := by
  obtain ⟨_,z,h,e⟩ := inspected changed (site n)
  rw [edited,board,e,show site n+248=site n+1+↑(247:Nat) by omega,complement]
  exact silent h _

theorem send (n : Nat) (v : Bool) :
    Watched.alarm.eventually (trial (run ((code n).row [true]) 196) (site n+248) v) ↔
      v=false := by
  rw [placed]
  have e := (generated n).2.2.2
  cases v
  · rw [←e,identity]
    refine ⟨fun _ => rfl,fun _ => ⟨946+129*n,?_⟩⟩
    rw [←run_add,show 196+(946+129*n)=1142+129*n by omega]
    exact (first n).1
  have q : trial (run (board n [true]) 196) (site n+248) true=edited n := by
    rw [edited,flip,e]
    rfl
  rw [q]
  exact ⟨fun f => False.elim (absent (suppression n) f),
    fun f => False.elim (Bool.false_ne_true f.symm)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
