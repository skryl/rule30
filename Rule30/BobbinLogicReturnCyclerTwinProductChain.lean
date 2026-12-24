import Rule30.BobbinLogicReturnCyclerTwinProduct

/-! Finite chains of multiply-adds in one queue. At every checkpoint
the live result is the next operand, in front of no additional data. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2600000

/-- Each instruction supplies a positive multiplier minus one, then the addend. -/
abbrev Schedule := List (Nat × Nat)

def compile (v : Tape) : Schedule → Tape
  | [] => v
  | (k,z)::xs => controller k z (compile v xs)

def eval : Schedule → Nat → Nat
  | [],y => y
  | (k,z)::xs,y => eval xs (value k y z)

def duration : Schedule → Nat
  | [] => 0
  | (k,_)::xs => time k + duration xs

theorem concatenate (v : Tape) (xs ys : Schedule) :
    compile v (xs++ys)=compile (compile v ys) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases p; rw [List.cons_append,compile,ih,compile]

theorem walk (v : Tape) (xs : Schedule) (y : Nat) :
    turns (Scale.start (compile v xs) y) (duration xs)=Scale.start v (eval xs y) := by
  induction xs generalizing y with
  | nil => rfl
  | cons p xs ih => cases p; rw [compile,duration,turns.add,operate,ih,eval]

def input (v : Tape) (xs : Schedule) (y : Nat) : Word :=
  Energy.literal 4 (compile v xs ++ Scale.unary y)

theorem install (v : Tape) (xs : Schedule) (y : Nat) :
    scan 0 (input v xs y)=Scale.start (compile v xs) y := Energy.install _ _

theorem checkpoint (v : Tape) (xs ys : Schedule) (y : Nat) :
    let w := input v (xs++ys) y
    read w (stamp w (duration xs))=Scale.start (compile v ys) (eval xs y) := by
  dsimp only
  rw [Fifo.exact,install,concatenate,walk]

theorem continues (v : Tape) (xs : Schedule) (y n : Nat) :
    let w := input v xs y
    read w (stamp w (duration xs+n))=turns (Scale.start v (eval xs y)) n := by
  dsimp only
  rw [Fifo.exact,install,turns.add,walk]

theorem lineAfter (v : Tape) (xs : Schedule) (y n : Nat) :
    let w := input v xs y
    line source w (stamp w (duration xs+n+1))=children (turns (Scale.start v (eval xs y)) n).ones := by
  dsimp only
  rw [stamp,produced,continues]

theorem empties (v : Tape) (xs : Schedule) (y : Nat) :
    (∃t,line source (input v xs y) t=[]) ↔ drains (Scale.start v (eval xs y)) := by
  rw [Fifo.halt,install,Depth.drop _ (duration xs),walk]

/-- A result encoded as two times a power of five can be tested, decremented
and branched on by any finite Scale plan, without a new installation. -/
theorem proceed (t : Scale.Plan) (xs : Schedule) (y n : Nat)
    (h : eval xs y=Scale.size n) :
    let w := input (Scale.compile t) xs y
    read w (stamp w (duration xs+Scale.sweeps t n))=Scale.eval t n := by
  dsimp only
  rw [continues,h,Scale.executes]

theorem incrementBy (t : Scale.Plan) (m n : Nat) :
    let w := literal (5^m-1) (Scale.size n) 0 (Scale.compile t)
    read w (stamp w (time (5^m-1)+Scale.sweeps t (m+n)))=Scale.eval t (m+n) := by
  dsimp only
  have h : value (5^m-1) (Scale.size n) 0=Scale.size (m+n) := by
    rw [value,Scale.size,Scale.size,Nat.add_zero,Nat.sub_add_cancel (Nat.pow_pos (by decide)),
      Nat.pow_add,Nat.mul_left_comm]
  rw [binary,h,Scale.executes]

theorem width (k y z : Nat) (v : Tape) :
    (literal k y z v).length =
      5*((left k).length+(script v).length+(right k).length+5*z+y)+4 := by
  have h : (Scale.unary y).length=y := Reel.ticks_size 4 y
  rw [literal,Energy.size,controller,List.length_append,List.length_append,
    List.length_append,List.length_append,Reel.ticks_size,h]
  rfl

theorem scriptSize (v : Tape) :
    (script v).length≤39795304+25*v.length := by
  have a := Drift.size (Scale.arrival 4 pulse) pulse v rfl
  have b := Drift.encode_size 7 4 (prepared v)
  change (prepared v).length≤7959060+5*v.length at a
  change (script v).length≤5*(prepared v).length+4 at b
  omega

theorem delaySize (k : Nat) :
    (left k).length+(right k).length≤60*((clock k+1)/2)^3+150 := by
  have a := Drift.deposit_size (clock k) (Drift.shifts 2)
  have b := Drift.deposit_size (clock k) (Drift.shifts 3)
  have c : Drift.price (clock k)≤30 := by unfold Drift.price;split <;> decide
  rw [show (Drift.shifts 2).length=2 from rfl] at a
  rw [show (Drift.shifts 3).length=3 from rfl] at b
  unfold left right
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product
