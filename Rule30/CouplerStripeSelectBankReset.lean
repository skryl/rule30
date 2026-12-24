import Rule30.CouplerStripeSelectBankCycle
import Rule30.CouplerStripeSelectBankReceiver

/-! The last ordinary write also clears C and sets D,
independently of its output. The register's next bit chooses
between these two newly initialized records. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Gate (Op)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap span)
open Rule30.WriteChain.Bank

variable {x : Row} {s P : Nat} {j : Int} {q : Bool}

theorem reset (h : Source x s j P) (g : ray x s j=q)
    (w : Window (ray x s) j (!q) (!q)) :
    memory x j (s+1)=(false,true) := by
  obtain ⟨a,c,d,_⟩ := w
  have e : memory x j s=(q,false) := by
    rw [memory,Carrier.advance,Carrier.advance x s (j+4),
      show j+3-2=j+1 by omega,show j+3-1=j+2 by omega,
      show j+4-2=j+2 by omega,show j+4-1=j+3 by omega,
      h.high,a,c,d]
    cases q <;> rfl
  rw [update h (Nat.le_refl _),e,address,g]
  cases q <;> rfl

theorem issue {t : Nat} (e : Visit x j t q true) :
    Command (ray x (t+2)) (j+4) q ∧
    ray x (t+2) (j+3)=q ∧ ray x (t+3) (j+5)=(!q) := by
  have g : ray x (t+1) (j+3)=false := congrArg Prod.fst e.2.1
  have v : ray x (t+1) (j+4)=true := congrArg Prod.snd e.2.1
  have p : ray x (t+2) (j+3)=q := congrArg Prod.fst e.2.2
  have r : ray x (t+2) (j+4)=(true ^^ (!q)) := congrArg Prod.snd e.2.2
  have a : ray x (t+2) (j+5)=true := by
    rw [show t+2=t+1+1 by omega,Carrier.advance,show j+5-2=j+3 by omega,
      show j+5-1=j+4 by omega,g,v]
    simp [localRule]
  rw [show (true ^^ (!q))=q by cases q <;> rfl] at r
  refine ⟨⟨r,by rw [show j+4+1=j+5 by omega,a]⟩,p,?_⟩
  rw [use e,a]
  simp

def choice (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) :=
  Gate.follow xs b ^^ Degree.command n w

theorem pulse (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) :
    let x := seed xs n w b
    let s := date xs n
    ray x s (↑(tap n)-2)=Degree.command n w ∧
    ray x (s+1) (tap n)=choice xs n w b := by
  have h := loaded xs n w b
  have e := Degree.write h (Nat.le_refl _)
  rw [Degree.equalPhase (tune xs n).2.2,h.2.1] at e
  exact e.2

theorem branch (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) :
    Visit (seed xs n w b) (tap n) (date xs n+1) (choice xs n w b) true := by
  have h := loaded xs n w b
  have a := (Quartet.installedEngine h).source
  exact attempt a (by omega) _ _ ⟨(pulse xs n w b).2,reset a h.2.1 (footer xs n w b)⟩

theorem addressAt (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) :
    let y := ray (seed xs n w b) (date xs n+3)
    let j : Int := tap n
    Command y (j+4) (choice xs n w b) ∧ y (j+3)=choice xs n w b ∧
    ray (seed xs n w b) (date xs n+4) (j+5)=(!choice xs n w b) :=
  issue (branch xs n w b)

end Rule30.WriteChain.Select.Bank
