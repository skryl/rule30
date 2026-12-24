import Rule30.CouplerStripeSelectBankDispatchAssign

/-! Choose a trigger independently of the desired word and
the running program's input. The final program instruction corrects
for the lower word's effect at the actual first-return date. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)

attribute [local irreducible] Carrier.ray Cascade.leave Cascade.index delay adjustment encode
attribute [local irreducible] Select.Bank.lag

def trigger (s n : Nat) := max 31 (interval n)+(3-(s+max 31 (interval n))%4)

def atLoad (xs : List Op) (n : Nat) := date (Relay.correct xs false) n

def digits (xs : List Op) (n : Nat) (v : Word) :=
  encode (atLoad xs n) (trigger (atLoad xs n) n) v n

def compensate (xs : List Op) (n : Nat) (v : Word) :=
  adjustment (atLoad xs n) (trigger (atLoad xs n) n) n (digits xs n v)

def code (xs : List Op) (n : Nat) (v : Word) := Relay.correct xs (compensate xs n v)

def build (xs : List Op) (n : Nat) (v : Word) (z : Bool) :=
  seed (code xs n v) n (digits xs n v) z

def pinAt (xs : List Op) (n : Nat) (v : Word) := pin (code xs n v) n

theorem schedule (s n : Nat) :
    interval n≤trigger s n ∧ 31≤trigger s n ∧ trigger s n≤max 31 (interval n)+3 ∧
      (s+trigger s n)%4=3 := by
  unfold trigger
  omega

theorem equality (xs : List Op) (n : Nat) (v : Word) :
    date (code xs n v) n=atLoad xs n := by
  have h : Gate.elapsed (code xs n v)=Gate.elapsed (Relay.correct xs false) := by
    rw [code,Relay.correct,Relay.correct,addTime,addTime]
    rfl
  rw [atLoad,date,date,(Select.Bank.aligned _).1,(Select.Bank.aligned _).1,h]

theorem initial (xs : List Op) (n : Nat) (v : Word) (z : Bool) :
    installed (build xs n v z) (atLoad xs n) n (digits xs n v)
      (Gate.follow xs z ^^ compensate xs n v) := by
  have h := Select.Bank.loaded (code xs n v) n (digits xs n v) z
  rw [equality,code,Relay.corrects] at h
  exact h

theorem onePin (xs : List Op) (n : Nat) (v : Word) :
    (∀z,Command (build xs n v z) (pinAt xs n v) z) ∧
      (∀j,j≠pinAt xs n v → build xs n v false j=build xs n v true j) ∧
      ∀z (j : Int),(j≤ -28*↑(atLoad xs n) → build xs n v z j=Carrier.background j) ∧
        (pinAt xs n v+1<j → build xs n v z j=false) := by
  refine ⟨fun _ => Select.Bank.initial _ _ _ _,fun _ h => Select.Bank.fixed _ _ _ _ h,?_⟩
  intro z j
  have e := Select.Bank.finite (code xs n v) n (digits xs n v) z j
  rw [equality] at e
  exact e

theorem starts (xs : List Op) (n : Nat) (v : Word) (z : Bool) (b : 2≤n) :
    let s := atLoad xs n
    let t := s+trigger s n
    let x := build xs n v z
    Cascade.Start x s t ∧ (∀i,i<n → Cascade.command x s t i=v i) ∧
      Cascade.command x s t n=Gate.follow xs z := by
  have h := initial xs n v z
  obtain ⟨l,a,_,p⟩ := schedule (atLoad xs n) n
  obtain ⟨e,f⟩ := preset _ _ _ v b l h
  refine ⟨Cascade.root (loaded h b) (Nat.add_le_add_left a _) p,e,?_⟩
  exact f.trans ((show ∀a b : Bool,((a ^^ b) ^^ b)=a by decide) _ _)

end Rule30.WriteChain.Select.Bank.Dispatch
