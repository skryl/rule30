import Rule30.MovingReelReedTrain

/-!
A frame starts with two copies of a flag. Zero separators isolate
the other bits. A veto erases the entire frame on the eastern pin.
The veto schedule alternates every frame, independent of the data.
-/
namespace Rule30.MovingReel.Reed
open DoubleRelay.Bobbin.Track (Alphabet)
open HiddenTile.Ivy.Fifo (Word)
open Spool (Frames block value width)

variable {α : Type} (a : Alphabet α) (flag : α → Bool)

def tag (x : Option α) := (x.map flag).getD false
def space (w : Word) := w.flatMap (fun b=>[b,false])
def frame (x : Option α) := tag flag x::tag flag x::false::space (block a x)
def stride := 2*width a+3
def stream (w : Frames α) := w.flatMap (frame a flag)

def mask : Bool → Frames α → Frames α
  | _,[] => []
  | d,x::w => (if d then none else x)::mask (!d) w

def pairs : Bool → Frames α → List Slot
  | _,[] => []
  | d,x::w => (frame a flag x).map (fun b=>(b,d)) ++ pairs (!d) w

theorem spaced (w : Word) : (space w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [space,List.flatMap_cons,List.length_append,←space,ih]
    simp;omega

theorem size (x : Option α) : (frame a flag x).length=stride a := by
  simp [frame,spaced,Spool.size,stride]

theorem span (w : Frames α) : (stream a flag w).length=stride a*w.length := by
  induction w with
  | nil => simp [stream]
  | cons x w ih =>
    rw [stream,List.flatMap_cons,List.length_append,size,←stream,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem schedule (d : Bool) (w : Frames α) :
    (pairs a flag d w).map Prod.fst=stream a flag w := by
  induction w generalizing d with
  | nil => rfl
  | cons x w ih =>
    rw [pairs,List.map_append,ih,List.map_map,stream,stream,List.flatMap_cons]
    simp [Function.comp_def,stream]

theorem count (d : Bool) (w : Frames α) :
    (pairs a flag d w).length=stride a*w.length := by
  rw [←List.length_map (f:=Prod.fst),schedule,span]

theorem blind (x : Option α) :
    (space (block a x)).map (fun _=>false)=space (block a none) := by
  unfold block space
  generalize List.range (width a)=w
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,List.map_cons,List.flatMap_cons,List.map_append,ih,List.flatMap_cons]
    rfl

theorem suppressed (d : Bool) (x : Option α) :
    ((frame a flag x).map (fun b=>(b,d))).map result=
      frame a flag (if d then none else x) := by
  cases d
  · simp [List.map_map,Function.comp_def,result]
  simp [List.map_map,Function.comp_def,result,frame,tag,blind]

theorem projected (d : Bool) (w : Frames α) :
    (pairs a flag d w).map result=stream a flag (mask d w) := by
  induction w generalizing d with
  | nil => rfl
  | cons x w ih =>
    rw [pairs,List.map_append,ih,suppressed,mask,stream,stream,List.flatMap_cons]

theorem unchanged (d : Bool) (w : Frames α) : (mask d w).length=w.length := by
  induction w generalizing d with
  | nil => rfl
  | cons x w ih => rw [mask,List.length_cons,ih,List.length_cons]

theorem clean (d : Bool) (w : Frames α) :
    (mask d w).filterMap id=Spool.select d w := by
  induction w generalizing d with
  | nil => rfl
  | cons x w ih =>
    rw [mask,List.filterMap_cons,Spool.select,ih]
    cases d <;> cases x <;> rfl

end Rule30.MovingReel.Reed
