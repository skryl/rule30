import Rule30.CouplerStripeSwitchArrivalVisit
import Rule30.CouplerStripeSwitchArrivalRace

/-! At the first raw marker the winning command and its own
operand are adjacent. One tick gives the data output and two ticks
write the leading command bit at the old operand site. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Triple (A B C code prior evaluate)

def letter (p : Bool × Bool) (q : Bool) := literal p (p.1 ^^ p.2 ^^ q)

def Delivery (x : Row) (p : Bool × Bool) (q : Bool) :=
  (∃t,first x t) ∧
    ∀t,first x t →
      read x t=letter p q ∧
      (Rule30.run x t (-323),Rule30.run x t (-322))=p ∧
      Rule30.run x t (-321)=q ∧
      Rule30.run x (t+1) (-322)=evaluate p q ∧
      Rule30.run x (t+2) (-321)=p.1

theorem symbols (m : Input) (d : Bool) :
    literal (code m) d=letter (code m) (operand m d) ∧
    (!(A m || B m))=(code m).1 := by
  unfold letter operand code prior
  cases A m <;> cases B m <;> cases C m <;> cases d <;> decide

theorem Leading.delivery {a : Program} {n : Nat} {m : Input} {d : Bool}
    (h : Leading a n m d) : Delivery (sheet a) (code m) (operand m d) := by
  refine ⟨⟨_,h.alarm.1⟩,?_⟩
  intro t z
  obtain ⟨c,f,u,v⟩ := h.visit z
  exact ⟨by rw [unique z h.alarm.1,h.alarm.2,(symbols m d).1],c,f,u,
    v.trans (symbols m d).2⟩

theorem Race.delivered (r : Race) : Delivery (sheet r.atSlot) r.choice r.data := by
  have a := r.lead.delivery
  unfold Race.chosen at a
  rwa [(stored _ _).1,(stored _ _).2] at a

def commonBit (a b c d : Nat) (q : Bool) : Race := ⟨(a,q),(b,q),(c,q),(d,q)⟩

theorem independentOperand (a b c d : Nat) (q : Bool) :
    let r := commonBit a b c d q
    Delivery (sheet r.atSlot) r.choice q := by
  let r := commonBit a b c d q
  have h : r.data=q := by
    unfold Race.data Race.selected
    split
    · rfl
    split
    · rfl
    split <;> rfl
  have y := r.delivered
  rwa [h] at y

end Rule30.WriteChain.Switch.Arrival
