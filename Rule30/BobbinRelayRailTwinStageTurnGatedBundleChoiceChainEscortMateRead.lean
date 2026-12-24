import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateScan

/-!
A single high selects the delay path. The earlier command bits are low on this same forward Rule 30 orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

variable {d j k m : Nat} {x : Row} {M : Machine} {s : Bool}
  {p q : Point} {i v : Fin 5}

def waitAt (p : Point) (d : Nat) (s : Bool) (i : Fin 5) (m : Nat) : State :=
  ⟨.wait i,Flow.Paths.join (Flow.Paths.join p (mark d s (value i) m)) Dwell.pin⟩

def sendAt (p : Point) (d : Nat) (s : Bool) (i : Fin 5) (m k : Nat) : State :=
  ⟨.send i,Flow.Paths.join (Flow.Paths.join p (pulse d s (value i) m k)) Dwell.pin⟩

theorem readLow (a : v.val=i.val+1)
    (t : tap x (readAt p i).pos=false) :
    step x d s (readAt p i)=readAt p v := by
  have y : i.val<4 := by omega
  have u : (⟨i.val+1,by omega⟩:Fin 5)=v := Fin.ext a.symm
  have z := increasing (i:=i) (k:=v) (by omega)
  have b : Flow.Paths.join (Flash.wall (value i) 0) (Flash.wall (value v-value i) 0)=
      Flash.wall (value v) 0 := by rw [Flash.add,Nat.add_sub_of_le (by omega)]
  dsimp only [readAt] at t
  simp only [step,readAt,sense,t,table,Bool.false_eq_true,ite_false,dif_pos y,u,
    slide _ Dwell.pin,Balanced.associating p (Flash.wall (value i) 0) (Flash.wall _ _),b]

theorem readHigh (t : tap x (readAt p i).pos=true) :
    step x d s (readAt p i)=waitAt p d s i 1 := by
  dsimp only [readAt] at t
  simp only [step,readAt,sense,t,table,ite_true,waitAt,slide _ Dwell.pin,
    Balanced.associating p (Flash.wall _ _) (runIn _ _ _),beginAt (present i)]

theorem headers (f : Port x M j) (l : ¬M.done j) (e : value i=Dwell.key M j)
    (s : Bool) (q : Point) (a : k≤i.val) :
    signal x M.d s q ↔ Emit x M.d s (readAt (hit M.d s j) (slot k)) q := by
  induction k with
  | zero => exact firstBit f s q
  | succ k ih =>
    have u := valSlot (k:=k) (by omega)
    have y := increasing (i:=slot k) (k:=i) (by omega)
    have w := headerBit f s l (present (slot k))
    have t : tap x (readAt (hit M.d s j) (slot k)).pos=false := by
      rw [Bool.eq_false_iff]
      exact fun v => (Nat.ne_of_lt y) ((w.mp v).symm.trans e.symm)
    rw [ih (by omega)]
    have b : (slot (k+1)).val=(slot k).val+1 := by rw [u,valSlot (by omega)]
    rw [←readLow b t,readAt,quiet (by intro i y;cases y)]

theorem waiting (f : Port x M j) (l : ¬M.done j) (e : value i=Dwell.key M j)
    (s : Bool) (q : Point) :
    signal x M.d s q ↔ Emit x M.d s (waitAt (hit M.d s j) M.d s i 1) q := by
  have t : tap x (readAt (hit M.d s j) i).pos=true :=
    (headerBit f s l (present i)).mpr e.symm
  rw [headers f l e s q (Nat.le_refl i.val),show slot i.val=i from Fin.ext (valSlot i.isLt),
    ←readHigh t,readAt,quiet (by intro i y;cases y)]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
