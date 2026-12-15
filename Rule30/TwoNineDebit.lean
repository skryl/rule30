import Rule30.TwoNinePipe

/-! An arbitrary predicate of the current packet controls subtraction
on an independent bank. The borrow starts the next nine-state packet,
with the entire continuation available for another instruction. -/
namespace Rule30.Two.Feedback.Nine.Debit
open Rotor.Front
open Rotor.Front.Pair.Compass.DoubleTape
open Pent.Debit (Chunk value)
open Recurrent
set_option Elab.async false

abbrev Register := List Chunk

def zero (w : Register) := decide (value (Pent.Debit.Bank.bits w)=0)
def result (w : Register) (b : Bool) := b && zero w

def load (w : Register) (y : Row) := Pent.Debit.Bank.load false w (Receive.load y)
def atBank (x : Row) := shift (frame x 22) 2

def source (x : Row) (w : Register) := Pent.Debit.Bank.source (atBank x) w
def written (x : Row) (w : Register) := Pent.Debit.Bank.result (atBank x) w

variable {x y : Row} {w : Register} {b : Bool} {s : State} {f : State → Bool}

theorem carry (h : Sense.Output x (load w y) b) :
    Pent.Debit.Bank.source (shift x 2) w=Pent.Debit.Bank.bits w ∧
    Pent.Debit.Bank.result (shift x 2) w=Five.Tandem.subtract (Pent.Debit.Bank.bits w) b ∧
    Sense.Output (run x (Pent.Debit.Bank.time w)) (Receive.load y) (result w b) := by
  have a : Pent.Down (shift x 2) (Pent.Debit.Bank.load false w (Receive.load y)) := by
    intro j hj
    rw [shift,shift,show j+ -2+2=j by omega]
    exact h.lower _ hj
  have m : Pent.Rewrite.Signal (shift x 2) (!b) := ⟨h.flag,h.high⟩
  obtain ⟨g,v,d,k⟩ := Pent.Debit.Bank.carry a m (fun _ => rfl)
  have e : Pent.Debit.enable false (!b)=b := by simp [Pent.Debit.enable]
  have r : Pent.Debit.Bank.borrow w false (!b)=result w b := by
    rw [Bool.eq_iff_iff,Pent.Debit.Bank.test,e,result,zero,Bool.and_eq_true,decide_eq_true_eq]
  rw [e] at v
  rw [Remote.translated] at d k
  rw [r] at k
  refine ⟨g,v,?_,k.1,k.2⟩
  intro j hj
  have z := d j hj
  rwa [shift,shift,show j+ -2+2=j by omega] at z

def make (f : State → Bool) (w : Register) (y : Row) :=
  Sense.lower (Sense.choose f) (load w y)

theorem live (h : Held x (make f w y) s) :
    source x w=Pent.Debit.Bank.bits w ∧
    written x w=Five.Tandem.subtract (Pent.Debit.Bank.bits w) (f s) ∧
    Held (after x 28 (Pent.Debit.Bank.time w)) y (Receive.label (result w (f s))) := by
  have a := Sense.separate h
  rw [Sense.chosen] at a
  obtain ⟨g,v,k⟩ := carry a
  refine ⟨g,v,?_⟩
  have step : after x 28 (Pent.Debit.Bank.time w)=frame (run (frame x 22) (Pent.Debit.Bank.time w)) 6 := by
    rw [←after_frame,←after_frame,←after_wait,←after_add,←after_add,Nat.zero_add,Nat.zero_add,Nat.add_zero]
    simp
  rw [step]
  exact Receive.resume k

def op (f : State → Bool) (w : Register) : Pipe where
  turns := 28
  delay := Pent.Debit.Bank.time w
  make := make f w
  next s := Receive.label (result w (f s))
  send := fun h => (live h).2.2

theorem duration (f : State → Bool) (w : Register) :
    (op f w).ticks=364+Pent.Debit.Bank.time w := rfl

theorem branch (h : Held x ((op f w).make y) s) :
    Receive.active (Nine.read ((op f w).output x))=true ↔
      f s=true ∧ value (Pent.Debit.Bank.bits w)=0 := by
  have g := ((op f w).send h).readout
  rw [Pipe.output,g]
  change Receive.active (Receive.label (result w (f s)))=true ↔ _
  rw [Receive.active_label,result,zero,Bool.and_eq_true,decide_eq_true_eq]

theorem again {g : State → Bool} {v : Register}
    (h : Held x (((op f w).seq (op g v)).make y) s) :
    written x w=Five.Tandem.subtract (Pent.Debit.Bank.bits w) (f s) ∧
    written ((op f w).output x) v=Five.Tandem.subtract (Pent.Debit.Bank.bits v)
      (g (Receive.label (result w (f s)))) ∧
    Held (((op f w).seq (op g v)).output x) y
      (Receive.label (result v (g (Receive.label (result w (f s)))))) := by
  have a : Held x (make f w (make g v y)) s := h
  obtain ⟨_,j,r⟩ := live a
  exact ⟨j,(live r).2.1,((op f w).seq (op g v)).send h⟩

end Rule30.Two.Feedback.Nine.Debit
