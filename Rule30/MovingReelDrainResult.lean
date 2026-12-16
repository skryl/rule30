import Rule30.MovingReelDrainVeto

/-! Read the real writer, pending bit, reread and empty tap. Four single edits each produce permanent silence. -/
namespace Rule30.MovingReel
namespace Drain
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Fast (Clock Top)
open Watched.Control.Motion.Vault hiding frame
open Ruler (frame)

open Resend.Drain (source time ends)

theorem values (b : Bool) :
    let c := gauge b
    c.row 3 (c.tap 2)=true ∧ c.row 21 (c.tap 4)=b ∧
    c.row 33 (c.tap 4)=b ∧ c.row 57 (c.tap 5)=b := by
  dsimp only
  rw [tap2,tap4,tap5]
  have a (t k : Nat) : (gauge b).row t (start+↑k)=(Ray.walk (bits b) t).testBit k := by
    rw [physical];exact (board b).run t k
  rw [show (203:Int)=↑(203:Nat) by rfl,show (200:Int)=↑(200:Nat) by rfl,
    show (198:Int)=↑(198:Nat) by rfl,a 3 203,a 21 200,a 33 200,a 57 198]
  cases b <;> decide +kernel

theorem empty :
    let q := gauge false
    Queue.Binary.State q (source false 4) 57 ∧
    (∀ k v, Queue.Binary.parse q 3 (q.row 57) k v=true ↔ k=4 ∧ v=[]) ∧
    (∀ t,¬Queue.Binary.Move q [2,1] (q.row 57) t) := by
  let q := gauge false
  have s : Queue.Binary.State q (source false 4) 57 := by
    obtain ⟨_,_,_,_,_,_,g⟩ := moves false 3 (.inr (by decide))
    exact g
  refine ⟨s,?_,?_⟩
  · intro k v
    exact (Queue.Binary.parsed q (n:=57) (j:=4) (u:=[]) (m:=3) rfl (Nat.zero_le _) k v).trans
      (by rw [eq_comm (a:=4)])
  intro t u
  exact ((Queue.Binary.transition q (loaded false) s).1.mp ⟨t,u⟩) rfl

theorem exactSignal (b : Bool) : rings (line b) ↔ ends b := by
  rw [Key.exact (Key.starting (lower b)) (receives b).1,(receives b).2,
    Resend.Drain.classification]

theorem report : first plain 3175 := by
  have z : run plain 156 (Key.tap station)=false := (receives false).2
  have h := Key.sent (Key.starting base) opening z
  rw [show 156+3+26*(station+2)=3175 by decide] at h
  exact h

theorem veto :
    let c := gauge false
    let stop (t j : Nat) := ¬rings (Retry.toggle (run plain t) (c.tap j+↑t))
    stop 3 2 ∧ stop 21 4 ∧ stop 33 4 ∧ stop 57 5 := by
  dsimp only
  rw [tap2,tap4,tap5]
  exact four

theorem endsOfPatch (b : Bool) :
    Base (line b) 9 47 ∧ ∀i≥1563,line b i=false := by
  refine ⟨lower b,?_⟩
  intro i l
  rw [show i=start+↑(i-start).toNat by rw [show start=1355 by decide];omega,board]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show bits b<2^208 by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by rw [show start=1355 by decide];omega)))

end Drain
end Rule30.MovingReel
