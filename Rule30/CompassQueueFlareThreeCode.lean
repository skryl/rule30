import Rule30.CompassQueueFlareThreeClock

/-! A fixed-tail encoding. The switch controller receives the
suffix only. Three physical cells represent the first three inputs. -/
namespace Rule30.ForwardLoom.Switch.Three
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)

open CTS (next)
open Prefix (alarm)

def width (w : Tape) := (cut w+39-left w).toNat
def code (ops : List Bool → Tape) : Encoding where
  left := (Switch.code ops (fun _ => .third)).left
  right := Watched.code.right
  start v := left (ops (v.drop 3))
  data v :=
    let w := ops (v.drop 3)
    List.ofFn fun i : Fin (width w) =>
      board w (v[0]?.getD false) (v[1]?.getD false) (v[2]?.getD false) (left w+↑i.val)

variable (f : List Bool → Tape) (a b c : Bool) (u : List Bool)

theorem fromWord (v : List Bool) :
    (code f).row v=board (f (v.drop 3)) (v[0]?.getD false)
      (v[1]?.getD false) (v[2]?.getD false) := by
  funext i
  rw [Encoding.row]
  simp only [code,List.drop_succ_cons,List.drop_zero,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  split
  · rename_i h
    rw [plate _ _ _ _ _ h]
    simp only [Switch.code,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show left (f (v.drop 3))+↑(i-left (f (v.drop 3))).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ _ _ (by unfold width at h;omega)]
  simp [Watched.code,Period.read]

theorem encoded : (code f).row (a::b::c::u)=board (f u) a b c :=
  fromWord f (a::b::c::u)

theorem changeFirst :
    Copy.flip ((code f).row (false::b::c::u)) (cut (f u)+12)=(code f).row (true::b::c::u) := by
  rw [encoded,encoded,firstFlip]

theorem changeSecond :
    Copy.flip ((code f).row (a::false::c::u)) (cut (f u)+5)=(code f).row (a::true::c::u) := by
  rw [encoded,encoded,secondFlip]

theorem changeThird :
    Copy.flip ((code f).row (a::b::false::u)) (cut (f u))=(code f).row (a::b::true::u) := by
  rw [encoded,encoded,thirdFlip]

def reader := clock (f u) a b c (launch 0 (a::b::c::u))

theorem installed : (reader f a b c u).x=(code f).row (a::b::c::u) := (encoded ..).symm

theorem observer :
    Halts next target.marked (CTS.initial program (a::b::c::u)) ↔
      ∃ i,(reader f a b c u).RawReport [1,1,0] 2 i 0 :=
  (reader f a b c u).rawObserver (p:=target) (loaded ..) rfl

theorem detected (h : Enough (f u)) :
    alarm.eventually ((code f).row (a::b::c::u)) ↔ (f u).foldl act (value a b c)=.first := by
  rw [encoded,Prefix.hears]
  have p := report _ a b c h
  by_cases e : (f u).foldl act (value a b c)=.first
  · exact iff_of_true (p.1 e).rings e
  exact iff_of_false (p.2 e) e

end Rule30.ForwardLoom.Switch.Three
