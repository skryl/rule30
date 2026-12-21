import Rule30.ComplexityWindowSensor

/-!
What a suffix-independent placement at two different times entails.
The number of preload periods is forced, as is the complete history
at the outgoing edge of the placed field.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {pack : Tape → Tape} {w d j k r : Nat}

theorem follow (u v : Trace) (s : Tape) :
    Repeat.unscan u (Repeat.unscan v s)=Repeat.unscan (v++u) s := by
  induction v generalizing s with
  | nil => rfl
  | cons q v ih => rw [List.cons_append,Repeat.unscan,Repeat.unscan,ih]

theorem pool (i j : Nat) (s : Tape) :
    reserve i (reserve j s)=reserve (i+j) s := by
  rw [reserve,reserve,reserve,follow,Nat.add_comm i,stack,stack,stack,append_train]

structure Installed (pack : Tape → Tape) (w r : Nat) : Prop where
  same : ∀s t i,i<w → pack s i=pack t i
  supply : ∀s,drop (pack s) w=reserve r s

def Placed (pack : Tape → Tape) (w j k : Nat) : Prop :=
  ∀s,drop (reserve j (pack s)) w=reserve k s

theorem trained (stock : Installed pack w r) (later : Placed pack w j k) (t : Tape) :
    stack r ++ walk (stack j) (pack t) w=stack k := by
  apply History.preloads
  intro s
  have h := later s
  rw [reserve,Race.Guard.Stable.after,stock.supply,Profile.cover (stock.same s t),
    reserve,follow] at h
  exact h

theorem periods (stock : Installed pack w r) (later : Placed pack w j k) :
    k=r+j := by
  have h := congrArg List.length (trained stock later History.clear)
  rw [List.length_append,Shift.span,stack,stack,stack,train_size,train_size,train_size] at h
  omega

theorem transmitted (stock : Installed pack w r) (later : Placed pack w j k) (t : Tape) :
    walk (stack j) (pack t) w=stack j := by
  have h := trained stock later t
  rw [periods stock later,stack,stack,stack,append_train] at h
  exact List.append_cancel_left h

theorem latest (stock : Installed pack w r) (later : Placed pack w j k) {t : Tape}
    (sensor : Sensor (pack t) w d) : 12*j < 94*d+868 :=
  age sensor (transmitted stock later t)

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
