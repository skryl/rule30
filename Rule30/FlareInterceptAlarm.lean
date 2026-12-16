import Rule30.FlareInterceptCode
import Rule30.FlareInterceptVeto
import Rule30.CompassQueueFlareVerdict

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

open Prefix (alarm fires)

theorem clearLamp (m t : Nat) : ¬alarm.fires (run (seed m false) t) := by
  rw [seed,clear,fires,lit,Mill.Socket.orbit,Mill.Socket.orbit,Mill.Socket.orbit,Mill.Socket.orbit]
  have z : ∀ i : Fin 11, ¬(bit (36+39*↑i.val)=false ∧ bit (37+39*↑i.val)=false ∧
      bit (38+39*↑i.val)=true ∧ bit (39+39*↑i.val)=true) := by decide +kernel
  rw [same (j:=36+39*↑(t%11:Nat)) (by omega),
    same (i:=38+(-1)+39*↑t) (j:=37+39*↑(t%11:Nat)) (by omega),
    same (i:=38+0+39*↑t) (j:=38+39*↑(t%11:Nat)) (by omega),
    same (i:=38+1+39*↑t) (j:=39+39*↑(t%11:Nat)) (by omega)]
  exact z ⟨t%11,by omega⟩

theorem lights (m : Nat) :
    First (fun t => alarm.fires (run (seed m true) t)) (tickAt (slot m)+40) := by
  have g := Mill.Station.alarm (armed (slot m))
  rw [show tickAt (slot m)+40=event (slot m)+1 by unfold event tickAt;omega]
  exact ⟨(fires _).mpr g.1,fun i l q => g.2 i l ((fires _).mp q)⟩

theorem alarmTime (m : Nat) :
    First (double (trace (seed m true) 2)) (tickAt (slot m)+39) := by
  rw [show tickAt (slot m)+39=event (slot m) by unfold event tickAt;omega]
  exact first _

theorem detector {m : Nat} (h : 0<m) (v : Bool) :
    (∃ t,double (trace (code.row (input m v)) 2) t) ↔
      Halts CTS.next CTS.halted (beginAt (input m v)) := by
  rw [encoded v h,language h]
  cases v
  · exact ⟨fun ⟨t,q⟩ => False.elim (silent (slot m) t q),by simp⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,(alarmTime m).1⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
