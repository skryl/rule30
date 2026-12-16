import Rule30.MovingReelSpindlePhase

/-!
The branch bit stays fixed across the scan. The other phase bit
is toggled by every selected letter. Thus both passes of a split
and release are folded into one receiver stream.
-/
namespace Rule30.MovingReel.Spindle
open Spool (Frames Small)
open DoubleRelay.Bobbin.Track (Controller count sweep)

variable {α : Type} (c : Controller α)

def combined (x : α) (p b : Bool) := (c.output p x).flatMap (c.output b)
def token (x : α) := shift (c.flag x)++lanes (combined c x)
def plain (x : α) := lanes (fun _ _=>c.output false x)
def pairs (v : List α) : Frames α :=
  let t := v.filter c.flag
  t.flatMap (fun _=>t.map fun _=>none)

def Short (w : List α) := ∀x∈w,∀p b,(combined c x p b).length≤2

theorem localStep (h : Small c 2) (w : List α) :
    select false false (w.flatMap (plain c))=w.flatMap (c.output false) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons,plain,word _ _ _ _ (h x false),ih,List.flatMap_cons]

theorem scans (w : List α) (p b : Bool) (s : Short c w) :
    select p b (w.flatMap (token c))=(sweep c p w).flatMap (c.output b) := by
  induction w generalizing p with
  | nil => rfl
  | cons x w ih =>
    have h : Short c w := fun z l=>s z (List.mem_cons_of_mem _ l)
    rw [List.flatMap_cons,token,List.append_assoc,toggle,word _ _ _ _ (s x (by simp) _ _),
      ih _ h,sweep,List.flatMap_append]
    rfl

theorem delay (v u : List α) :
    v.flatMap (fun _=>u.map fun _=>(none : Option α))=
      List.replicate (v.length*u.length) none := by
  have e (w : List α) : w.map (fun _=>(none : Option α))=List.replicate w.length none := by
    induction w with
    | nil => rfl
    | cons x w ih => rw [List.map_cons,ih];rfl
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [List.flatMap_cons,ih,e,List.length_cons,Nat.succ_mul,Nat.add_comm,
      List.replicate_append_replicate]

theorem prelude (v : List α) (r : Frames α) :
    select false false (pairs c v++r)=
      select false (DoubleRelay.Bobbin.Track.Twin.odd (count c v)) r := by
  simp only [pairs,delay,square,count]

end Rule30.MovingReel.Spindle
