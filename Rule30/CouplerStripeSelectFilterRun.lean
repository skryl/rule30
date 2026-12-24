import Rule30.CouplerStripeSelectFilterPins

/-! Actual operand sites throughout the finite program, literal delivery of both computed outputs, and exact readback at every later full return. -/
namespace Rule30.WriteChain.Select.Filter
open Switch.Register (right Shared)
open Latch (Inlet Carry State Op)
open Return (Lower)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap span installed)
open Rule30.WriteChain.Bank

theorem runAt (rs : List Op) (o : Op) (qs : List Op) (s : State)
    (n : Nat) (w : Nat → Bool) :
    let xs := rs++o::qs
    let x := patch xs n w s
    let t := 66*rs.length+56
    let j := Latch.pos (entry (trim xs n)) qs-offset xs n
    Command (right x t) (j+16) (Latch.result rs s).1 ∧
      right x t (j+22)=(Latch.result rs s).2 := by
  intro xs x t j
  let d := trim xs n
  let i := Latch.pos (entry d) qs
  have g := Latch.visit (tray d) (entry d) (by unfold entry;omega) rs o qs s
  have v : 0<i := by unfold i Latch.pos entry;omega
  have p (k : Int) (l : 0≤k) :
      right x t (j+k)=right (feed xs d s) t (i+k) := by
    rw [show j+k=i+k-offset xs n by unfold j i d;omega]
    exact read xs n w s _ _ (by omega)
  rw [Command,p _ (by decide),show j+16+1=j+17 by omega,p _ (by decide),p _ (by decide)]
  exact ⟨⟨g.1.1,by rw [show i+17=i+16+1 by omega];exact g.1.2⟩,g.2⟩

def decision (n : Nat) (w : Degree.Word) (z : State) :=
  (z.1 == Degree.command n w) && z.2

theorem literal (xs : List Op) (n : Nat) (w : Degree.Word) (s : State) :
    let z := Latch.result xs s
    let x := patch xs n w s
    let t := date xs n
    let j : Int := tap n
    (∀i,i<n → ray x t (tap i)=w i) ∧
    ray x t (j-3)=Degree.command n w ∧
    ray x t (j-2)=z.1 ∧ ray x t (j-1)=false ∧ ray x t j=z.2 ∧
    ray x (t+1) (j-1)=(Degree.command n w ^^ z.1) := by
  have h := portReady xs n w s
  have p := Query.sameRow h
  have e := Query.flag h
  rw [Degree.equalPhase (tune xs n).2] at p e
  exact ⟨Query.At.lower h,p,h.ask,h.gate,h.data,e⟩

theorem execute (xs : List Op) (n : Nat) (w : Degree.Word) (s : State) (k : Nat) :
    let z := Latch.result xs s
    let x := patch xs n w s
    let t := Query.visit (date xs n) n k
    installed x t n w (decision n w z) := by
  have h := Query.even (portReady xs n w s) k
  rw [Query.value,Degree.equalPhase (tune xs n).2,Query.answer,Bool.false_or] at h
  exact h

end Rule30.WriteChain.Select.Filter
