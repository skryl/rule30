import Rule30.CouplerStripeAbacusTable

/-! A genuine single-cell timing switch. Once the four-site
head is 1100 after an intact pair, the next bit alone controls the
first repair of 11 to 01. Every continuation after that bit works. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Armed (x : Row) (i : Nat) :=
  (∀j≤(2:Int)*↑i,x j=stripe j) ∧
  x (2*↑i+1)=true ∧ x (2*↑i+2)=true ∧ x (2*↑i+3)=false ∧ x (2*↑i+4)=false
def pin (x : Row) (i : Nat) := x (2*↑i+5)

variable {x : Row} {i : Nat}

theorem Armed.fire (h : Armed x i) :
    Mark (step x) i true (pin x i) ∧
      (pin x i=true → Duplex.tail (step x) i=true) := by
  let w : Int := 2*↑i
  have a : step x (w+1)=false := by
    rw [step,Int.add_sub_cancel,h.1 _ (by omega),high,show w+1+1=w+2 by omega,
      h.2.1,h.2.2.1]
    rfl
  have b : step x (w+2)=false := by
    rw [step,show w+2-1=w+1 by omega,h.2.1,h.2.2.1]
    rfl
  have c : step x (w+3)=true := by
    rw [step,show w+3-1=w+2 by omega,show w+3+1=w+4 by omega,h.2.2.1,
      h.2.2.2.1,h.2.2.2.2]
    rfl
  have d : step x (w+4)=pin x i := by
    rw [step,show w+4-1=w+3 by omega,show w+4+1=w+5 by omega,
      h.2.2.2.1,h.2.2.2.2,pin]
    cases x (w+5) <;> rfl
  refine ⟨⟨Duplex.advance h.1,a,b,c,d⟩,?_⟩
  intro p
  have g : step x (w+5)=true := by
    rw [step,show w+5-1=w+4 by omega,h.2.2.2.2,show x (w+5)=true from p]
    rfl
  rw [Duplex.tail,g]
  rfl

theorem Armed.switch (h : Armed x i) :
    Duplex.Wait x i (again (pin x i)) := by
  have f := h.fire
  have a : ¬Duplex.settled x i := fun e => Bool.false_ne_true (e.1.symm.trans h.2.1)
  have k : ∀t,Duplex.Wait (step x) i t → Duplex.Wait x i (t+1) := by
    intro t g
    refine ⟨?_,?_⟩
    · intro u l
      cases u with
      | zero => exact a
      | succ u =>
        rw [Nat.add_comm u 1,run_add]
        exact g.1 u (by omega)
    rw [Nat.add_comm,run_add]
    exact g.2
  cases p : pin x i with
  | false =>
    rw [p] at f
    exact k _ (Duplex.four f.1)
  | true =>
    have b := f.2 p
    rw [p] at f
    have c := (Duplex.pulse f.1).2.2.2.2 rfl
    rw [b] at c
    exact k _ (Duplex.long f.1 (Duplex.six c))

end Rule30.WriteChain.Abacus
