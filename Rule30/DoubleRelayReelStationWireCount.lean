import Rule30.DoubleRelayReelStationWireTrial

/-!
The same initial infinite row has a recurring alarm. A single change
of the generated contact at visit n+1 reduces it to one alarm. A single
change at the same site one visit later instead removes all alarms.
-/
namespace Rule30.DoubleRelay.Reel.Station.Wire
open Nand (touched)
set_option Elab.async false

def prior (n : Nat) := period*(n+1)

variable {x : Row} {n : Nat}

theorem contacts (h : Live x (arm n) 0 idle false) :
    run x (prior n+12) 1=false ∧ run x (delay n+12) 1=true := by
  rw [run_add,run_add x (delay n)]
  exact ⟨(once h).ready.contact,(generated h).ready.contact⟩

theorem justNow (g : Live x (arm n) (n+1) high true) (k : Nat) :
    marked x k ↔ k=0 := by
  cases k with
  | zero => exact iff_of_true ((markedAt g).mpr rfl) rfl
  | succ k =>
    have a := g.next
    rw [show arm n (n+1)=true by simp [arm]] at a
    rw [show k+1=1+k by omega,shifted]
    exact iff_of_false ((not_congr (lock a (afterArm n) k)).mpr (by decide)) (by omega)

theorem single (g : Live x (arm n) (n+1) high true) (t : Nat) :
    lamp.fires (run x t) ↔ t=910 := by
  rw [g.detect]
  constructor
  · rintro ⟨k,e,h⟩
    rwa [(justNow g k).mp h] at e
  · rintro rfl
    exact ⟨0,rfl,(justNow g _).mpr rfl⟩

theorem one (h : Live x (arm n) 0 idle false) (t : Nat) :
    (lamp.fires (atContact x (prior n) t) ↔ t=prior n+910) ∧
    (observed (atContact x (prior n)) t ↔ t=prior n+910) := by
  have g : Live (run x (prior n)) (arm n) (n+1) (true,false) true := once h
  rw [sameColumn g,sameLamp g]
  by_cases z : t<prior n
  · rw [pastInput g z]
    have a := (firstAlarm h).2 t (by unfold prior delay period at *;omega)
    rw [atInput,trial,if_pos z,h.equivalent]
    exact ⟨iff_of_false a (by omega),iff_of_false a (by omega)⟩
  rw [futureInput g (by omega),atInput,trial,if_neg z]
  have a : Live (Feed.Digit.b.edit (run x (prior n))) (arm n) (n+1) high true := g.edit .b
  rw [single a]
  omega

theorem none (h : Live x (arm n) 0 idle false) (t : Nat) :
    ¬lamp.fires (atContact x (delay n) t) ∧ ¬observed (atContact x (delay n)) t := by
  have g : Live (run x (delay n)) (arm n) (n+2) (true,true) true := generated h
  rw [sameColumn g,sameLamp g]
  exact suppression h .b t

theorem counts (n t : Nat) (r : Row) :
    let x := initial n r
    (watch x t ↔ ∃ k,n+2≤k ∧ t=moment k) ∧
    (observed (atContact x (prior n)) t ↔ t=moment (n+1)) ∧
    ¬observed (atContact x (delay n)) t := by
  have h := startIdle n r
  exact ⟨(h.equivalent t).symm.trans (recurring h t),(one h t).2,(none h t).2⟩

end Rule30.DoubleRelay.Reel.Station.Wire
