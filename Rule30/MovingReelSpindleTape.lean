import Rule30.MovingReelSpindleRoute

/-!
The delay is one frame for each ordered pair of selected tokens
in the first bank. It aligns the branch bit without computing the
parity of that bank in the encoder.
-/
namespace Rule30.MovingReel.Spindle
open DoubleRelay.Bobbin
open Track (kind count)
open Track.Twin
open Weave.Counter (Program)
open Spool (Frames)

variable {Q : Type} (P : Program Q) (q : Q) (u v : Bank)

def left : List (Cell Q) → List (Cell Q)
  | .token r x::w => .token r x::left w
  | _ => []

def route (w : List (Cell Q)) : Frames (Cell Q) :=
  let c := controller P
  match kind c w with
  | .prefix => pairs c (left w)++w.flatMap (token c)
  | .localStep => w.flatMap (plain c)
  | _ => []

theorem first : left (load q u v)=u.map (Cell.token q) := by
  induction u with
  | nil => rfl
  | cons x u ih => exact congrArg (Cell.token q x :: ·) ih

theorem hits : count (controller P) (left (load q u v))=size (axis (P q)) u := by
  rw [first,count]
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.map_cons,List.filter_cons,size_cons,
      show (controller P).flag (.token q x)=hit (axis (P q)) x from rfl]
    cases hit (axis (P q)) x <;> simp [ih]

theorem smallPair (h : mode (P q)=.prefix) :
    Short (controller P) (load q u v) := by
  intro x hx p b
  simp only [load,List.mem_append,List.mem_map,List.mem_cons] at hx
  rcases hx with ⟨_,_,rfl⟩|rfl|⟨_,_,rfl⟩
  all_goals cases b <;> simp [combined,controller,out,h]

theorem broadcast (b : Bool) :
    (checked q u v b).any (controller P).flag=b := by
  have g (x : Bank) : (x.map (Cell.held q)).any (controller P).flag=false := by
    induction x with
    | nil => rfl
    | cons a x ih => rw [List.map_cons,List.any_cons,ih];rfl
  rw [checked,List.any_append,List.any_cons,g,g]
  cases b <;> rfl

theorem paired (eq : size (axis (P q)) u=size (axis (P q)) v)
    (h : mode (P q)=.prefix) :
    select false false (route P (load q u v))=advance P (load q u v) := by
  have e := (Track.Twin.split P q u v eq h).step
  rw [route,advance,loadedKind,h,if_pos rfl]
  change select false false (pairs _ _++_) = _
  rw [prelude,hits,scans _ _ _ _ (smallPair _ _ _ _ h)]
  have a : Track.step (controller P) (load q u v)=
      Track.sweep (controller P) false (load q u v) := by rw [Track.step,loadedKind,h]
  rw [←a,e,Track.step,checkedKind]
  change _=(checked _ _ _ _).flatMap ((controller P).output ((checked _ _ _ _).any _))
  rw [broadcast]

theorem accurate (eq : size (axis (P q)) u=size (axis (P q)) v) :
    select false false (route P (load q u v))=advance P (load q u v) := by
  have m : mode (P q)=.halt ∨ mode (P q)=.localStep ∨ mode (P q)=.prefix := by
    cases P q <;> simp [mode]
  rcases m with h|h|h
  · simp [route,advance,Track.step,loadedKind,h,select]
  · simpa [route,advance,Track.step,loadedKind,h] using
      localStep (controller P) (small P) (load q u v)
  exact paired P q u v eq h

theorem correct {s : Two.Config Q} {w : List (Cell Q)} (h : Holds s w) :
    select false false (route P w)=advance P w := by
  obtain ⟨u,v,a,b,rfl⟩ := h
  exact accurate P _ _ _ (same a b _)

end Rule30.MovingReel.Spindle
