import Rule30.ForwardLoomBendAlarm
import Rule30.Locality

/-! Independent one-cell replacement tests. The nine-site
detector at the actual second return has three separate controls.
There is no claim of permanent silence for arbitrary edited rows. -/
namespace Rule30.ForwardLoom.Bend
open HiddenTile.Cascade (set)

variable (n : Nat) (b : Bool)

def received := run (input n b) (date n)

theorem timing : Gate (run (received n b) 20) := by
  rw [received,←run_add]
  cases b
  · change Gate (run (idle n) (deadline n))
    have h : run (idle n) (deadline n)=clock 0 := by
      funext i
      rw [still,day,Int.sub_self]
    rw [h]
    exact finalStamp
  exact mark n

theorem fixed {x : Row} {t : Nat} {j : Int} (a : Gate (run x t)) (l : -65+↑t<j)
    (v : Bool) : Alarm (run (set x j v) t) ↔ run (set x j v) t (-4)=true := by
  have h (i : Int) (w : i≤ -65) : run (set x j v) t i=run x t i := by
    apply light_cone
    intro z _ e
    rw [HiddenTile.Cascade.set,if_neg (by omega)]
  exact ⟨fun g => g.2,fun g => ⟨⟨fun k => (h _ (by omega)).trans (a.1 k),
    (h _ (by omega)).trans a.2⟩,g⟩⟩

theorem read (u : Bool) :
    Alarm (run (set (received n b) 0 u) 20) ↔ u=false := by
  rw [fixed (timing n b) (by decide)]
  have e := ((arrive n b).program u).2.2.2.2.1
  rw [show 20=10+10 by decide,run_add]
  rw [received,e]
  cases u <;> decide

theorem rewrite (u : Bool) :
    Alarm (run (set (run (received n b) 10) (-4) u) 10) ↔ u=true := by
  have h := timing n b
  rw [show 20=10+10 by decide,run_add] at h
  rw [fixed h (by decide),received,((arrive n b).natural.2.1.transfer u).2]

theorem load (u : Bool) :
    Alarm (run (set (run (received n b) 16) (-8) u) 4) ↔ u=true := by
  have h := timing n b
  rw [show 20=16+4 by decide,run_add] at h
  rw [fixed h (by decide),received,show 16=10+6 by decide,run_add]
  exact iff_of_eq (congrArg (fun v => v=true) ((arrive n b).natural.2.2.2.2.2 u))

end Rule30.ForwardLoom.Bend
