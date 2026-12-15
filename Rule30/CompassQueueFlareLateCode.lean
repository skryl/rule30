import Rule30.CompassQueueFlareLateClock

/-! The same finite presentation works for empty and short
inputs. A switch controller can inspect length and the suffix only. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open Pulse (Word)
open ForwardLoom.Switch (Tape)
open CTS (next)

def width (v : Tape) := (coord v 79-left v).toNat
def encoding (ops : Nat → Word → Tape) : Encoding where
  left := ⟨List.ofFn (fun i : Fin 143 => bit (19-↑i.val)),by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start w := left (ops w.length (w.drop 2))
  data w :=
    let v := ops w.length (w.drop 2)
    List.ofFn fun i : Fin (width v) => board v w (left v+↑i.val)

variable (f : Nat → Word → Tape) (w : Word)

theorem fromWord :
    (encoding f).row w=board (f w.length (w.drop 2)) w := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  split
  · rename_i h
    rw [plate _ _ _ h]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show left (f w.length (w.drop 2))+↑(i-left (f w.length (w.drop 2))).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ (by unfold width at h;omega)]
  have z (j : Nat) : Watched.code.right.read j=false := by simp [Watched.code,Period.read]
  exact z _

theorem changeFirst :
    Copy.flip ((encoding f).row (false::w)) (coord (f (w.length+1) (w.drop 1)) 74)=
      (encoding f).row (true::w) := by
  rw [fromWord,fromWord,List.drop_succ_cons,List.length_cons,firstChange,List.drop_succ_cons,List.length_cons]

theorem changeSecond (a : Bool) :
    Copy.flip ((encoding f).row (a::false::w)) (coord (f (w.length+2) w) 67)=
      (encoding f).row (a::true::w) := by
  rw [fromWord,fromWord]
  exact secondChange _ a w

def reader := clock (f w.length (w.drop 2)) w

theorem placed : (reader f w).x=(encoding f).row w := (fromWord ..).symm

theorem rawObserver :
    Halts next target.marked (CTS.initial program w) ↔
      ∃ i,(reader f w).RawReport [1,0] 1 i 0 :=
  (reader f w).rawObserver (p:=target) (loaded ..) rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
