import Rule30.TrackSpoolFiveFourth

/-! Reusing the live groups for the fourth sweep. Only one
shape is enabled for the whole board, controlled by the last
panel's clear bit. The incoming clear bit selects the weight
of a prefix or suffix when both parities are identical. -/
namespace Rule30.TrackSpool.Five.Fourth
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 3200000

def form (f : Bool) : Shape := if f then .both else .zero
def count (n : Nat) (p q f fresh : Bool) (v : Rail) :=
  if f then n*16 else match v with
    | .outer => weight n p q (if fresh then .zero else .four)
    | .odd => weight n p q .one
    | .inner => weight n p q .two
    | _ => 0

def group (x : Row) (z : Int) (s r n : Nat) (p q f y : Bool) (v : Rail) :=
  let a := probe x s z 0 14
  (List.range (count n p q f a v)).flatMap fun i => slot x z s r i v f y (form f)
def fieldAt (x : Row) (z : Int) (s r n : Nat) (p q f y : Bool) :=
  let g := group x z s r n p q f y
  g .outer ++ g .odd ++ g .inner
def tape (x : Row) (z : Int) (s r n : Nat) (p q f y : Bool) : Nat → Word
  | 0 => []
  | m+1 => fieldAt x z s r n p q f y ++ tape x (Second.lower z r) s r n p q f y m

variable {x : Row} {z : Int} {s r n d : Nat} {b : Bool} {u : Count} {bs : Word}

theorem bound (p q f a : Bool) (v : Rail) (n : Nat) : count n p q f a v≤16*n := by
  have w (u : Count) : weight n p q u≤16*n := by
    cases u <;> cases p <;> cases q <;> simp [weight] <;> omega
  cases v <;> cases f <;> simp [count] <;> first | omega | exact w _

theorem advance (n : Nat) : 3*n≤Front.age n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have g := Nat.pow_le_pow_right (show 0<2 by decide) (show 2≤40*Front.age n+3 by omega)
    rw [Front.age];omega

theorem budget (d : Nat) : 3840*Depth.maximum d≤Depth.radius d := by
  have h := advance (Depth.boundary (Depth.maximum d) true)
  unfold Depth.radius Depth.horizon Depth.date Front.stamp
  have e : Depth.boundary (Depth.maximum d) true=24*Depth.maximum d-1 := rfl
  omega

theorem bank (h : Live x s z u r (b::bs)) (a : u.valid b)
    (l : 0<n) (t : 3840*n≤r) (p q f y : Bool) (v : Rail) :
    group (run x s) z s r n p q f y v=if v.on u b then
      Lanes.text f y ((form f).repeat (count n p q f u.clear v)) else [] := by
  have g := bound p q f u.clear v n
  have c : probe (run x s) s z 0 14=u.clear := by
    rw [point (parts h).1 (by omega) (by decide),(marks _).2.2.2];rfl
  simp only [group,c]
  rw [Depth.repeatBank _ (if v.on u b then (form f).block f y else []) _
    (fun i w => Five.item h a (by omega) _ _ _ _)]
  cases v.on u b <;> simp only [Bool.false_eq_true,↓reduceIte,Depth.noBits,tiles]

theorem written (h : Live x s z u r (b::bs)) (a : u.valid b)
    (l : 0<n) (t : 3840*n≤r) (p q f y : Bool) :
    fieldAt (run x s) z s r n p q f y=Lanes.text f y (branch n p q f u b) := by
  simp only [fieldAt,bank h a l t]
  cases u <;> cases b <;> cases f <;>
    simp [Rail.on,form,count,Shape.repeat,Count.valid,Count.odd,Count.clear,branch] at a ⊢ <;>
    first | rfl | contradiction | cases y <;> rfl

theorem content (h : Live x s z u r bs) (a : u.fits bs)
    (l : 0<n) (t : 3840*n≤r) (p q f y : Bool) :
    tape (run x s) z s r n p q f y bs.length=Lanes.text f y (emit (branch n p q f) u bs) := by
  induction bs generalizing z u with
  | nil => cases y <;> rfl
  | cons b bs ih =>
    have g := Count.parts a
    rw [List.length_cons,tape,written h g.1 l t,ih (pass h).1 g.2,emit,Lanes.text_append]

end Rule30.TrackSpool.Five.Fourth
