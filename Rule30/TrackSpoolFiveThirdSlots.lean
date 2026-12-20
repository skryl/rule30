import Rule30.TrackSpoolFiveThird

/-! All physical words of the third X and Y. Only the outer,
inner and odd live groups remain. The outer group already reads
the incoming clear bit, which distinguishes the growing prefix
from an equally phased suffix after four cold positions. -/
namespace Rule30.TrackSpool.Five.Third
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 3200000

def form (p q fresh : Bool) : Rail → Shape
  | .outer => if p && q && fresh then .both else .zero
  | .inner => if !p && q then .both else .zero
  | _ => .zero
def count (n : Nat) (p q fresh : Bool) : Rail → Nat
  | .outer => if p then (if q && fresh then n*8 else n*4) else n
  | .odd => n/4
  | .inner => if !p && q then n*2 else n
  | _ => 0

def group (x : Row) (z : Int) (s r n : Nat) (p q f y : Bool) (v : Rail) :=
  let a := probe x s z 0 14
  (List.range (count n p q a v)).flatMap fun i => slot x z s r i v f y (form p q a v)
def fieldAt (x : Row) (z : Int) (s r n : Nat) (p q f y : Bool) :=
  let g := group x z s r n p q f y
  g .outer ++ g .odd ++ g .inner
def tape (x : Row) (z : Int) (s r n : Nat) (p q f y : Bool) : Nat → Word
  | 0 => []
  | m+1 => fieldAt x z s r n p q f y ++ tape x (Second.lower z r) s r n p q f y m

variable {x : Row} {z : Int} {s r n d : Nat} {b : Bool} {u : Count} {bs : Word}

theorem bound (p q f : Bool) (v : Rail) (n : Nat) : count n p q f v≤8*n := by
  cases v <;> cases p <;> cases q <;> cases f <;> simp [count] <;> omega

theorem budget (d : Nat) : 1920*Depth.maximum d≤Depth.radius d := by
  have g (n : Nat) : n≤Front.age n := by
    induction n with
    | zero => omega
    | succ n ih => have := Front.grows n;omega
  have h := g (Depth.boundary (Depth.maximum d) true)
  unfold Depth.radius Depth.horizon Depth.date Front.stamp
  have e : Depth.boundary (Depth.maximum d) true=24*Depth.maximum d-1 := rfl
  omega

theorem bank (h : Live x s z u r (b::bs)) (a : u.valid b)
    (l : 0<n) (t : 1920*n≤r) (p q f y : Bool) (v : Rail) :
    group (run x s) z s r n p q f y v=if v.on u b then
      Lanes.text f y ((form p q u.clear v).repeat (count n p q u.clear v)) else [] := by
  have g := bound p q u.clear v n
  have c : probe (run x s) s z 0 14=u.clear := by
    rw [point (parts h).1 (by omega) (by decide),(marks _).2.2.2];rfl
  simp only [group,c]
  rw [Depth.repeatBank _ (if v.on u b then (form p q u.clear v).block f y else []) _
    (fun i w => Five.item h a (by omega) _ _ _ _)]
  cases v.on u b <;> simp only [Bool.false_eq_true,↓reduceIte,Depth.noBits,tiles]

theorem written (h : Live x s z u r (b::bs)) (a : u.valid b)
    (l : 0<n) (t : 1920*n≤r) (p q f y : Bool) :
    fieldAt (run x s) z s r n p q f y=Lanes.text f y (branch n p q u b) := by
  simp only [fieldAt,bank h a l t]
  cases u <;> cases b <;> cases p <;> cases q <;>
    simp [Rail.on,form,count,Shape.repeat,Count.valid,Count.odd,Count.clear,branch,output,low] at a ⊢ <;>
    first | rfl | contradiction | cases y <;> rfl

theorem content (h : Live x s z u r bs) (a : u.fits bs)
    (l : 0<n) (t : 1920*n≤r) (p q f y : Bool) :
    tape (run x s) z s r n p q f y bs.length=Lanes.text f y (emit (branch n p q) u bs) := by
  induction bs generalizing z u with
  | nil => cases y <;> rfl
  | cons b bs ih =>
    have g := Count.parts a
    rw [List.length_cons,tape,written h g.1 l t,ih (pass h).1 g.2,emit,Lanes.text_append]

end Rule30.TrackSpool.Five.Third
