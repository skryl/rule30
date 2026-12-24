import Rule30.CouplerStripeSelectBankResponseRead

/-! The lower field is a physical clock of exact period P.
The two controller rays at the preceding rank already rule out a
smaller period. One full return through the guard forces a period
on those two rays for all future ticks. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (Agree ray)
open Cascade (index)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed)

attribute [local irreducible] Carrier.ray

def Restored (x : Row) (j t d : Nat) :=
  Agree (↑j-1) (ray x (t+d)) (ray x t)

def Exact (x : Row) (j p : Nat) :=
  ∀t d,Restored x j t d → p ∣ d

variable {x : Row} {s n m j t d : Nat} {w : Word} {q : Bool}

theorem future (a : Restored x j t d) {r : Nat} (l : t≤r) :
    Restored x j r d := by
  have h := Carrier.Agree.after a (r-t)
  rw [←Carrier.add,←Carrier.add,Nat.add_sub_of_le l,show t+d+(r-t)=r+d by omega] at h
  exact h

theorem lower (a : Restored x j t d) {i : Nat} (b : i+10≤j) {r : Nat} (l : t≤r) :
    Quartet.word x i (r+d)=Quartet.word x i r := by
  have e := future a l
  rw [Quartet.word,Quartet.word,e _ (by omega),e _ (by omega)]

theorem period (h : installed x s n w q) (m : Nat) (b : n<m) :
    Exact x (index x s m) (interval m) := by
  cases m with
  | zero => omega
  | succ m =>
    intro t d a
    have y : index x s m+10≤index x s (m+1) := Quartet.spaced h m
    have g : 2*interval m ∣ d :=
      (Quartet.newEngine h m).least d t (fun _ l => lower a y l)
    rwa [Cascade.double,←Nat.two_mul]

end Rule30.WriteChain.Select.Bank.Response
