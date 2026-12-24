import Rule30.CounterBranchRelayOutcomes

/-! The raw first conjunction and the three-input conjunction recur at fixed locations. The addressed bit is the selected input, with its complement halfway between reads. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {q r s : Bool}

theorem laterRead (h : Outcome q r s) (n : Nat) :
    ray (input q r s) (time+24*n) 1=(q && r) ∧
    ray (input q r s) (time+24*n) 1580=(q && r && s) ∧
    ray (input q r s) (time+24*n) (upper (q && r) s)=mux q r s ∧
    ray (input q r s) (time+24*n+12) (upper (q && r) s)=(!mux q r s) := by
  have l : 1580<upper (q && r) s := by unfold upper;split <;> cases s <;> decide
  have f := h.far.double.multiple n
  have g := f _ (Int.le_refl _)
  have b := h.far.flip (24*n)
  rw [g,h.stored] at b
  rw [show time+24*n+12=time+(24*n+12) by omega,Carrier.add _ time (24*n),Carrier.add _ time (24*n+12)]
  exact ⟨(f _ (by omega)).trans h.low,(f _ (by omega)).trans h.conjunction,
    g.trans h.stored,b⟩

theorem lowerRead (h : Outcome q r s) (a : (q && r)=true) (n : Nat) :
    ray (input q r s) (time+6+12*n) 1577=s := by
  have l : 1577<upper (q && r) s := by unfold upper;split <;> cases s <;> decide
  have f := (h.far.before.multiple n).repeat 6 1577 (by omega)
  rw [←Carrier.add,←Carrier.add,←Nat.add_assoc] at f
  exact f.trans (h.selected a)

theorem truth (q r s : Bool) (n : Nat) :
    ray (input q r s) (time+24*n) (upper (q && r) s)=(if s then r else q) :=
  (laterRead ((result q r).1 s) n).2.2.1

theorem highFixed (q r s : Bool) (n : Nat) :
    ray (input q r s) (time+24*n) 1580=(q && r && s) :=
  (laterRead ((result q r).1 s) n).2.1

end Rule30.CounterBranch.Relay
