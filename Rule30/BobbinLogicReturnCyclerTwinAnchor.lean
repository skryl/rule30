import Rule30.BobbinLogicReturnCyclerTwinFront

/-!
Finite checks for the front control of a steady rightward writer.
The same prefix returns at both durations on all three low digits.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below)
set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

def root : Tape := [2,3,2,3,4,3,4]

def result : Tape → Tape → Tape
  | [],w => w
  | p::ps,w => result ps (Exact.sendFast p w).ones

theorem result.eq (s w : Tape) : result s w=below w s := by
  induction s generalizing w with
  | nil => rfl
  | cons p s ih => rw [result,Exact.sendFast.eq,ih,below]

def observes : Tape → Tape → Tape → Bool
  | [],_,[] => true
  | p::s,w,q::t =>
    let a := Exact.sendFast p w
    a.write==q && observes s a.ones t
  | _,_,_ => false

theorem observes.iff (s w t : Tape) : observes s w t=true ↔ act w s=t := by
  induction s generalizing w t with
  | nil => cases t <;> simp [observes,act]
  | cons p s ih =>
    cases t with
    | nil => simp [observes,act]
    | cons q t => rw [observes,Exact.sendFast.eq,Bool.and_eq_true,beq_iff_eq,ih,
        act,List.cons.injEq]

theorem returned (left : Bool) {r : Digit} (e : Low r) :
    below root (full left r)=root := by
  rw [←result.eq]
  unfold Low at e
  decide +revert +kernel

theorem short (left : Bool) (k : Fin 8) :
    act (root.take k.val) (path left 0)≠required left 0 := by
  rw [Ne,←observes.iff]
  decide +revert +kernel

theorem later (left : Bool) :
    (path left 0).tail ≠ (required left 0).tail := by decide +revert +kernel

theorem restrict (d : Digit) :
    below [d] (full true 0).tail=root ∨
      (below [4+d] (full true 2).tail).head?=some 0 := by
  rw [←result.eq,←result.eq]
  decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
