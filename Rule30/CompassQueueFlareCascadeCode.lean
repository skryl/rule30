import Rule30.CompassQueueFlareCascadeClock

/-! A fixed-tail encoding. The switch controller receives the
length and suffix. Three cells represent the first three inputs. -/
namespace Rule30.ForwardLoom.Switch.Cascade
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)

open CTS (next)
open Prefix (alarm)

def width (w : Tape) := (cut w+40-left w).toNat
def code (ops : Nat → List Bool → Tape) : Encoding where
  left := (Switch.code (ops 0) (fun _ => .third)).left
  right := Watched.code.right
  start v := left (ops v.length (v.drop 3))
  data v :=
    let w := ops v.length (v.drop 3)
    List.ofFn fun i : Fin (width w) =>
      board w (v[0]?.getD false) (v[1]?.getD false) (v[2]?.getD false) (left w+↑i.val)

variable (f : Nat → List Bool → Tape) (a b c : Bool) (u : List Bool)

theorem fromWord (v : List Bool) :
    (code f).row v=board (f v.length (v.drop 3)) (v[0]?.getD false)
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
    rw [show left (f v.length (v.drop 3))+↑(i-left (f v.length (v.drop 3))).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ _ _ (by unfold width at h;omega)]
  simp [Watched.code,Period.read]

theorem encoded : (code f).row (a::b::c::u)=board (f (u.length+3) u) a b c :=
  fromWord f (a::b::c::u)

theorem changeFirst :
    Copy.flip ((code f).row (false::b::c::u)) (cut (f (u.length+3) u)+11)=(code f).row (true::b::c::u) := by
  rw [encoded,encoded,firstFlip]

theorem changeSecond :
    Copy.flip ((code f).row (a::false::c::u)) (cut (f (u.length+3) u)+5)=(code f).row (a::true::c::u) := by
  rw [encoded,encoded,secondFlip]

theorem changeThird :
    Copy.flip ((code f).row (a::b::false::u)) (cut (f (u.length+3) u))=(code f).row (a::b::true::u) := by
  rw [encoded,encoded,thirdFlip]

def reader (v : List Bool) := clock (f v.length (v.drop 3)) (v[0]?.getD false)
  (v[1]?.getD false) (v[2]?.getD false) (launch 0 v)

variable (v : List Bool)

def start := value (v[0]?.getD false) (v[1]?.getD false) (v[2]?.getD false)

theorem installed : (reader f v).x=(code f).row v := (fromWord ..).symm

theorem observer :
    Halts next target.marked (CTS.initial program v) ↔
      ∃ i,(reader f v).RawReport [3,1,0] 2 i 0 :=
  (reader f v).rawObserver (p:=target) (loaded ..) rfl

theorem detected (h : Enough (f v.length (v.drop 3))) :
    alarm.eventually ((code f).row v) ↔
      (f v.length (v.drop 3)).foldl act (start v)=.first := by
  rw [fromWord,Prefix.hears]
  have p := report _ (v[0]?.getD false) (v[1]?.getD false) (v[2]?.getD false) h
  by_cases e : (f v.length (v.drop 3)).foldl act (start v)=.first
  · exact iff_of_true (p.1 e).rings e
  exact iff_of_false (p.2 e) e

end Rule30.ForwardLoom.Switch.Cascade
