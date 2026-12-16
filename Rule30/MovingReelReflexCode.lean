import Rule30.MovingReelReflexTrain

/-!
Two fixed veto clocks run through the input. The first alternates
every frame and the second every two frames. The second gate sees
the first gate's result, including its zeros, on every data bit.
-/
namespace Rule30.MovingReel.Reflex
open DoubleRelay.Bobbin.Track (Alphabet)
open Spool (Frames select)
open Reed (frame stream mask stride)

variable {α : Type} (a : Alphabet α) (f : α → Bool)

def thin : Bool → Frames α → Frames α
  | _,[] => []
  | d,g::v => (if d then [] else [g])++thin (!d) v

def dual : Bool → Bool → Frames α → Frames α
  | _,_,[] => []
  | d,u,g::v => (if d || u then none else g)::dual (!d) (u ^^ d) v

def pulses : Bool → Bool → Frames α → List Slot
  | _,_,[] => []
  | d,u,g::v => (frame a f g).map (fun b=>((b,d),u))++pulses (!d) (u ^^ d) v

def series (w : Frames α) := pulses a f false false w
def row (w : Frames α) := board (series a f w)

theorem raw (d u : Bool) (w : Frames α) :
    (pulses a f d u w).map (fun s=>s.1.1)=stream a f w := by
  induction w generalizing d u with
  | nil => rfl
  | cons g w ih =>
    rw [pulses,List.map_append,ih,List.map_map]
    simp [stream,Function.comp_def]

theorem count (d u : Bool) (w : Frames α) :
    (pulses a f d u w).length=stride a*w.length := by
  rw [←List.length_map (f:=fun s : Slot=>s.1.1),raw,Reed.span]

theorem primary (d u : Bool) (w : Frames α) :
    (pulses a f d u w).map early=stream a f (mask d w) := by
  induction w generalizing d u with
  | nil => rfl
  | cons g w ih =>
    rw [pulses,List.map_append,ih,mask,stream,stream,List.flatMap_cons]
    apply congrArg (· ++ _)
    simpa only [early,List.map_map,Function.comp_def] using Reed.suppressed a f d g

theorem secondary (d u : Bool) (w : Frames α) :
    (pulses a f d u w).map late=stream a f (dual d u w) := by
  induction w generalizing d u with
  | nil => rfl
  | cons g w ih =>
    rw [pulses,List.map_append,ih,dual,stream,stream,List.flatMap_cons]
    apply congrArg (· ++ _)
    cases d <;> cases u <;>
      simp [List.map_map,early,late,Reed.result,Function.comp_def,frame,Reed.tag,Reed.blind]

theorem first (d : Bool) (w : Frames α) :
    (mask d w).filterMap id=(thin d w).filterMap id := by
  induction w generalizing d with
  | nil => rfl
  | cons g w ih =>
    rw [mask,List.filterMap_cons,ih,thin]
    cases d <;> cases g <;> rfl

theorem second (d u : Bool) (w : Frames α) :
    (dual d u w).filterMap id=select (u ^^ d) (thin d w) := by
  induction w generalizing d u with
  | nil => rfl
  | cons g w ih =>
    rw [dual,List.filterMap_cons,ih,thin]
    cases d <;> cases u <;> cases g <;> rfl

theorem length (d u : Bool) (w : Frames α) :
    (dual d u w).length=w.length := by
  induction w generalizing d u with
  | nil => rfl
  | cons _ _ ih => rw [dual,List.length_cons,ih,List.length_cons]

end Rule30.MovingReel.Reflex
