import Rule30.QuickStopCadencePlaneEdit

/-! In each diagnostic the two older queued bits c and zero survive. A newly appended pair follows both of them. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Plane

open Triplet (Cfg)

def thirdState := stateAt (controls true false) 2
def fourthState := CTS.next thirdState

inductive Ready : Cfg → Prop where
  | finalInput : Ready fourthState
  | cycle (p : Bool) : Ready (cyclicState p false)

variable {s : Cfg} {x : Row} {n : Nat}

theorem Ready.advance (h : Ready s) : ¬CTS.halted s ∧ Ready (CTS.next s) := by
  cases h with
  | finalInput => exact ⟨(by intro q;cases q),.cycle false⟩
  | cycle p =>
    rw [(transition p false).1]
    exact ⟨(transition p false).2.2.2,.cycle _⟩

theorem Ready.raw (h : Ready s) (r : Rel n s x) :
    head (port s x)=s.tape.headD false := by
  have v := (r.held h.advance.1).1
  rw [Cadence.head,pace r.warm] at v
  rw [head,pace r.warm]
  cases h with
  | finalInput => exact v
  | cycle p =>
    rw [(transition _ _).2.2.1,(transition _ _).2.1] at v ⊢
    cases p
    · rw [if_neg (by decide)] at v ⊢
      rw [v,Bool.false_and]
    rw [if_pos (by decide)] at v ⊢
    exact v

theorem Ready.decode (h : Ready s) (r : Rel n s x) : read n (port s x)=s.tape := by
  induction n generalizing s x with
  | zero =>
    rw [read,if_neg (mt r.empty.mp h.advance.1)]
    cases r with
    | done d => exact False.elim (h.advance.1 d)
    | loop p v =>
      rw [marker v,pace v.1.primed,(transition _ _).2.2.1]
      rfl
  | succ n ih =>
    have d := h.advance.1
    rw [read,if_neg (mt r.empty.mp d),arrive r.warm d]
    simp only [ih h.advance.2 (r.drop d),h.raw r,r.write d]
    exact recover d

end Rule30.Quick.Stop.Free.Port.Cadence.Plane
