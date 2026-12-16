import Rule30.TagRelayApexBridgeFaultColumn
import Rule30.HiddenTileHollyApexClearAlarm

/-! Compose an in-flight first-high erasure and a later pending-output erasure in the same physical visit. Neither operation reads the phase. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open Fir (view)
open HiddenTile.Holly.Home.Four (Store)
open Sixteen.Switch (Table)
namespace Bridge.Fault
open Repeater (Mask)
namespace Dual
set_option maxHeartbeats 1200000
variable {x v y : Row} {n t : Nat} {i : Nibble}

abbrev L := Repeater.length

/-- Late fault at +175, applied to the actual row after the early event. -/
def interrupt (x : Row) (early : Bool) :=
  Repeater.Clear.erase (attempt x early 541271) 175

def segment (x : Row) (early late : Bool) (t : Nat) :=
  if late=true ∧ 541271≤t then run (interrupt x early) (t-541271)
  else attempt x early t

theorem tail (x : Row) (early : Bool) (u : 2066≤t) (k : Nat) :
    attempt x early (t+k)=run (attempt x early t) k := by
  cases early
  · simp only [attempt,Bool.false_eq_true,if_false,run_add]
  simp only [attempt,if_true,Loss.trial,if_neg (by omega : ¬t+k<2066),
    if_neg (by omega : ¬t<2066),←run_add,show t+k-2066=t-2066+k by omega]

theorem cross {n : Nat} (g : Ready x (Cross.issue n y) i) (l : 148≤n) :
    Store (view (run (Loss.erase x) (1515+10*n)) (↑n-1229)) y (Cross.arrive i) := by
  by_cases e : i=5
  · subst i
    exact arrived g l
  rw [Loss.unchanged (r:=Cross.reader) (n:=n) (y:=Cross.supply y) g l e,←run_add,
    show 2066+(1515+10*n)=3581+10*n by omega]
  exact Cross.arrived g l

theorem entry (F : Table) (g : Ready x ((compile F).tape y) i) (early : Bool) :
    Store (view (attempt x early 541235) 170) (Lift.supply y) (output (F i)) := by
  cases early
  · rw [attempt,if_neg (by decide)]
    exact Repeater.Clear.entry F g
  let s := script F
  have z : gap s=43639 := by
    rw [gap,show Sixteen.Switch.distance s=42240 from
      (Sixteen.Switch.geometry (target F)).2]
  have c := cross (n:=gap s)
    (y:=Sixteen.Switch.issue s (Lift.supply y)) g (by omega)
  have b := Sixteen.Switch.action (target F) c
  have e : view (run (view (run (Loss.erase x) (1515+10*gap s))
      (↑(gap s)-1229)) 101264) (-42240)=view (attempt x true 541235) 170 := by
    funext k
    rw [attempt,if_pos rfl,Loss.trial,if_neg (by decide),z,Fir.view_run,
      ←run_add,view,view,view]
    rw [show (1515+10*43639+101264:Nat)=541235-2066 by decide,
      show (↑(43639:Nat):Int)-1229+(-42240+k)=170+k by omega]
  rwa [e,target,before] at b

theorem pending (F : Table) (g : Ready x ((compile F).tape y) i) (early : Bool)
    (a : F i=5) : attempt x early 541271 175=true := by
  have b := Repeater.Clear.sample (entry F g early)
  rw [a,Fir.view_run,view,←tail x early (by decide)] at b
  exact b.trans (by decide +kernel)

theorem delayed (F : Table) (g : Ready x ((compile F).tape y) i) (early : Bool) :
    Ready (run (interrupt x early) 407) y (Repeater.Clear.silence (F i)) := by
  have b := Repeater.Clear.landed (entry F g early)
  have e : Repeater.Clear.erase (run (view (attempt x early 541235) 170) 36) 5=
      view (interrupt x early) 170 := by
    funext k
    rw [Repeater.Clear.erase,Fir.view_run,view,view,interrupt,Repeater.Clear.erase,
        ←tail x early (by decide)]
    simp only [show (170:Int)+k=175 ↔ k=5 by omega]
  have d : view (run (view (interrupt x early) 170) 407) (-170)=run (interrupt x early) 407 := by
    funext k
    rw [Fir.view_run,view,view,show (170:Int)+(-170+k)=k by omega]
  rwa [e,d,Bridge.after] at b

theorem advance (F : Table) (g : Ready x ((compile F).tape y) i) (early late : Bool) :
    Ready (segment x early late L) y (if late then Repeater.Clear.silence (F i) else F i) := by
  cases late
  · rw [segment,if_neg (by simp),if_neg (by decide)]
    exact newState F g early
  rw [segment,if_pos (by decide),if_pos rfl,show L-541271=407 by decide]
  exact delayed F g early

theorem safe (x : Row) (early late : Bool) (l : t≤L) :
    segment x early late t sensor=attempt x early t sensor := by
  rw [segment]
  split
  · rename_i h
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h.2
    rw [Nat.add_sub_cancel_left,tail x early (by decide)]
    apply light_cone
    intro j _ u
    rw [interrupt,Repeater.Clear.erase,if_neg (by unfold sensor at u;change _≤541678 at l;omega)]
  rfl

end Dual
end Bridge.Fault


end Rule30.TagRelay.Apex
