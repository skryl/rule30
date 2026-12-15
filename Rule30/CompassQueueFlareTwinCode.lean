import Rule30.CompassQueueFlareTwinClock

/-! A fixed-tail encoding. The switch controller receives the
suffix only. Two physical cells represent the first two inputs. -/
namespace Rule30.ForwardLoom.Switch.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Growth (program target)
open CTS (next)
open Prefix (alarm)

def width (w : Tape) := (cut w+22-left w).toNat
def code (ops : List Bool → Tape) : Encoding where
  left := (Switch.code ops (fun _ => .third)).left
  right := Watched.code.right
  start v := left (ops (v.drop 2))
  data v :=
    let w := ops (v.drop 2)
    List.ofFn fun i : Fin (width w) =>
      board w (v[0]?.getD false) (v[1]?.getD false) (left w+↑i.val)

variable (f : List Bool → Tape) (b c : Bool) (u : List Bool)

theorem encoded : (code f).row (b::c::u)=board (f u) b c := by
  funext i
  rw [Encoding.row]
  simp only [code,List.drop_succ_cons,List.drop_zero,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  split
  · rename_i h
    rw [plate _ _ _ _ h]
    simp only [Switch.code,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show left (f u)+↑(i-left (f u)).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ _ (by unfold width at h;omega)]
  simp [Watched.code,Period.read]

theorem changeFirst :
    Copy.flip ((code f).row (false::c::u)) (cut (f u)+6)=(code f).row (true::c::u) := by
  rw [encoded,encoded,firstFlip]

theorem changeSecond :
    Copy.flip ((code f).row (b::false::u)) (cut (f u))=(code f).row (b::true::u) := by
  rw [encoded,encoded,secondFlip]

def reader := clock (f u) b c (launch 0 (b::c::u))

theorem installed : (reader f b c u).x=(code f).row (b::c::u) := (encoded ..).symm

theorem observer :
    Halts next target.marked (Growth.begin (b::c::u)) ↔
      ∃ i,(reader f b c u).RawReport [6,4,0,0] 3 i 0 :=
  (reader f b c u).rawObserver (p:=target) (loaded ..) rfl

theorem detected (h : Enough (f u)) :
    alarm.eventually ((code f).row (b::c::u)) ↔ (f u).foldl act (value b c)=.first := by
  rw [encoded,Prefix.hears]
  have a := report _ b c h
  by_cases e : (f u).foldl act (value b c)=.first
  · exact iff_of_true (a.1 e).rings e
  exact iff_of_false (a.2 e) e

end Rule30.ForwardLoom.Switch.Twin
