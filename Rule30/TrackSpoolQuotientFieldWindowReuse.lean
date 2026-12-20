import Rule30.TrackSpoolQuotientFieldWindowRaw
import Rule30.TrackSpoolQuotientFieldLink

/-!
The low input changes on every visit. On one branch, a borrow
therefore alternates with no borrow. On the other, a Toffoli
write alternates with a hold. An edit of the high result reaches
the next high operand without altering the low operand.
-/
namespace Rule30.TrackSpool.Quotient.Field.Window
open LampStop.Octave (Op)
open Channel (flipAt)
open Ruler (frame)
open Order

namespace Order
variable (o : Order) (p : Port) (m : Nat)

theorem advance : o.enter p (m+1)=o.enter p m+p.period := by
  rw [enter,enter,epoch,epoch,Port.tick,Port.tick,Nat.mul_succ]
  omega

theorem changing (q : Fin 8) (v : List Op) (i : Nat) :
    let x := board q v
    let a := port x v.length i
    (o.args a (m+1) x).1=(!(o.args a m x).1) := by
  let x := board q v
  let a := port x v.length i
  let t := a.period*m+wait a.d (fun _ => 8)+fromTick o.schedule a
  have f : frame (stage x v.length) (t+a.period) a.ray=(!frame (stage x v.length) t a.ray) :=
    (rays q v).flip i t
  have e : o.enter a m=age v.length+t := by
    rw [enter,epoch,Port.tick]
    exact Nat.add_assoc ..
  rw [stage,←Ruler.add,←Ruler.add,←Nat.add_assoc,←e,←advance] at f
  exact f

def edit (x : Row) := flipAt (run x (o.leave p m)) (o.output p m-1)

def revisit (x : Row) :=
  pair (run (o.edit p m x) (o.enter p (m+1)-o.leave p m)) (o.input p (m+1))

theorem reread (x : Row) :
    o.revisit p m x=((o.args p (m+1) x).1,!(o.args p (m+1) x).2) := by
  have a : Rightmost (o.edit p m x) (run x (o.leave p m)) (o.output p m-1) := by
    refine ⟨by simp [edit,flipAt],?_⟩
    intro r h
    rw [edit,flipAt,if_neg (by omega)]
  have l := o.bound p m
  have h := a.after (o.enter p (m+1)-o.leave p m)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt l),
    show o.output p m-1+↑(o.enter p (m+1)-o.leave p m:Nat)=o.input p (m+1)-1 by
      unfold output input;omega] at h
  exact Prod.ext (h.2 _ (show o.input p (m+1)>o.input p (m+1)-1 by omega))
    ((show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ h.1)

/-- The altered high is consumed by the next execution under the
original instruction. Its low operand and full eastern history agree. -/
theorem consumes {x : Row} {b : Bool} (h : Matches (frame x (epoch p (m+1))) p b) :
    pair (run (o.edit p m x) (o.leave p (m+1)-o.leave p m)) (o.output p (m+1)) =
      o.apply b ((o.args p (m+1) x).1,!(o.args p (m+1) x).2) := by
  have l := o.bound p m
  let t := o.enter p (m+1)-o.leave p m
  have a : Rightmost (o.edit p m x) (run x (o.leave p m)) (o.output p m-1) := by
    refine ⟨by simp [edit,flipAt],?_⟩
    intro r e
    rw [edit,flipAt,if_neg (by omega)]
  have d := a.after t
  rw [←run_add,show o.leave p m+t=o.enter p (m+1) by unfold t;omega,
    show o.output p m-1+↑t=o.input p (m+1)-1 by unfold output input t;omega] at d
  have e := o.arbitrary p (m+1) h (run (o.edit p m x) t)
    (fun r g => d.2 _ (by omega))
  rw [←run_add,show t+o.cost p=o.leave p (m+1)-o.leave p m by
    rw [←o.spent];unfold t;omega] at e
  rw [←o.reread]
  exact e

end Order

def toggled (o : Order) (p : Port) (m : Nat) (x : Row) :=
  (o.result p m x).2 ^^ (o.args p m x).2

theorem branch (q : Fin 8) (v : List Op) (i m : Nat) :
    let x := board q v
    let p := port x v.length i
    if bit q v then
      toggled .gate p (m+1) x=(!toggled .gate p m x) ∧
      Order.dec.result p m x=Order.dec.args p m x
    else
      toggled .dec p (m+1) x=(!toggled .dec p m x) ∧
      Order.gate.result p m x=Order.gate.args p m x := by
  have h : ∀a b : Bool,(a ^^ b ^^ a)=b := by decide
  dsimp only
  split
  · rename_i e
    simp only [toggled,Order.performed,Order.apply,e,Order.changing,if_true,Bool.true_and]
    exact ⟨by simp only [h], trivial⟩
  rename_i e
  have a := Bool.eq_false_iff.mpr e
  simp only [toggled,Order.performed,Order.apply,a,Order.changing,Bool.false_and,if_false,
    Bool.false_eq_true,Bool.xor_false]
  exact ⟨by simp only [h],trivial⟩

theorem pair_program (w : Tape) (o : Order) (i m : Nat) :
    let x := Divide.program w
    let p := Divide.place w i
    o.result p m x=o.apply (Divide.flag w) (o.args p m x) := by
  have a := o.performed m 0 (Link.script w) i
  dsimp only at a
  rw [Link.size,Divide.computed] at a
  exact a

end Rule30.TrackSpool.Quotient.Field.Window
