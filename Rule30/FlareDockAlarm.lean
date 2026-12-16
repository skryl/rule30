import Rule30.FlareDockCode

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

open Prefix (alarm fires)

theorem clearLamp (m t : Nat) : ¬alarm.fires (run (launch m false) t) := by
  rw [shoreEq]
  intro h
  obtain ⟨a,b⟩ := shield m
  exact a.silent b ⟨t,(fires _).mp h⟩

theorem silent (m t : Nat) : ¬double (trace (launch m false) 2) t := by
  apply Mill.Socket.Quiet.absent
  intro u
  rw [trace,westOf _ _ (by rw [distance];unfold point base;omega)]
  rfl

theorem lights (m : Nat) :
    First (fun t => alarm.fires (run (launch m true) t)) (tickAt (slot m)+40) := by
  have g := Mill.Station.alarm (high m)
  rw [show tickAt (slot m)+40=event (slot m)+1 by unfold event tickAt;omega]
  exact ⟨(fires _).mpr g.1,fun i l q => g.2 i l ((fires _).mp q)⟩

theorem alarmTime (m : Nat) :
    First (double (trace (launch m true) 2)) (tickAt (slot m)+39) := by
  rw [show tickAt (slot m)+39=event (slot m) by unfold event tickAt;omega]
  exact (high m).pair

theorem detector {m : Nat} (h : 0<m) (v : Bool) :
    (∃ t,double (trace (code.row (input m v)) 2) t) ↔
      Halts CTS.next CTS.halted (beginAt (input m v)) := by
  rw [encoded h v,language h]
  cases v
  · exact ⟨fun ⟨t,q⟩ => False.elim (silent m t q),by simp⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,(alarmTime m).1⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
