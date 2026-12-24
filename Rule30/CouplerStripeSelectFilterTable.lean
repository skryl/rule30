import Rule30.CouplerStripeSelectFilterRun

/-! On a single physical instruction the result has odd parity over the two program inputs and all n lower bits, for every positive width n. The current lower word selects one of two functions of the physical input pair. -/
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

open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot)

def vec (n : Nat) (w : Degree.Word) : State := (w n,w (n+1))
def table (n : Nat) (w : Degree.Word) :=
  decision n w (Latch.result [.set] (vec n w))

theorem evaluation (n : Nat) (w : Degree.Word) :
    table n w=(if Degree.command n w then w n else ((!w n) && w (n+1))) := by
  change ((w n == Degree.command n w) && (w (n+1) || w n))=_
  exact (show ∀a b p : Bool, ((a == p) && (b || a))=(if p then a else ((!a) && b))
    by decide) _ _ _

theorem slotForm (n : Nat) (w : Degree.Word) (a b : Bool) :
    table n (slot (slot w n a) (n+1) b)=
      (if Degree.command n w then a else ((!a) && b)) := by
  have e : Degree.command n (slot (slot w n a) (n+1) b)=Degree.command n w := by
    apply Degree.lowerOnly
    intro i l
    rw [slot,if_pos (by omega),slot,if_pos l]
  have u : slot (slot w n a) (n+1) b n=a := by simp [slot]
  have v : slot (slot w n a) (n+1) b (n+1)=b := by simp [slot]
  rw [evaluation,e,u,v]

theorem foldTable (n : Nat) :
    Degree.parity (n+2) (table n)=Degree.parity n (fun w => !Degree.command n w) := by
  rw [Degree.parity,Degree.parity]
  apply congrArg (Degree.parity n)
  funext w
  rw [slotForm,slotForm,slotForm,slotForm]
  cases Degree.command n w <;> rfl

theorem degree (n : Nat) (l : 0<n) : Degree.parity (n+2) (table n)=true := by
  rw [foldTable,←Degree.odd n]
  cases n with
  | zero => omega
  | succ n =>
    rw [Degree.parity,Degree.parity]
    apply congrArg (Degree.parity n)
    funext w
    exact (show ∀a b : Bool, ((!a) ^^ (!b))=(a ^^ b) by decide) _ _

def board (n : Nat) (w : Degree.Word) := patch [.set] n w (vec n w)
def epoch (n k : Nat) := Query.visit (date [.set] n) n k

theorem allTurns (n : Nat) (w : Degree.Word) (k : Nat) :
    (∀i,i<n → ray (board n w) (epoch n k) (tap i)=w i) ∧
    ray (board n w) (epoch n k) (tap n)=table n w := by
  have e := execute [.set] n w (vec n w) k
  exact ⟨Strip.Head.Train.Compare.Order.Bridge.Bank.lower e,e.2.1⟩

theorem everyInput (n : Nat) (l : 0<n) (i : Nat) (h : i<n+2) :
    ∃w z : Degree.Word,Degree.sameExcept (n+2) i w z ∧ w i≠z i ∧
    ∀k,ray (board n w) (epoch n k) (tap n)≠ray (board n z) (epoch n k) (tap n) := by
  obtain ⟨w,z,p,e,a⟩ := Degree.each _ _ (degree n l) i h
  refine ⟨w,z,p,e,?_⟩
  intro k
  rw [(allTurns _ _ _).2,(allTurns _ _ _).2]
  exact a

end Rule30.WriteChain.Select.Filter
