import Rule30.CouplerStripeSelectBankRelayFrame

/-! At a phase-zero reading the tap bits themselves identify
one of the eight phases. No external temporal table is needed to
make the receiver modes synchronize. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.ClockLoad (Three)

def line (v : Three) (n : Nat) := sampleAt v (31+n)

variable {x : Row} {s u : Nat}

theorem synchronized (g : Board x s) (l : s≤u) (p : u%4=0)
    (k : Nat) (b : 16≤k) : frame x (u+k)=sampleAt (frame x u).1 k := by
  let v := (frame x u).1
  have a (n : Nat) : ray x (u+n) ↑(30:Nat)=(sampleAt v n).1.1 :=
    congrArg Prod.fst (measures g l p n)
  have d (n : Nat) : ray x (u+n) ↑(118:Nat)=(sampleAt v n).1.2.1 :=
    congrArg (fun z : Three => z.2.1) (measures g l p n)
  have e (n : Nat) : ray x (u+n) ↑(214124:Nat)=(sampleAt v n).1.2.2 :=
    congrArg (fun z : Three => z.2.2) (measures g l p n)
  refine Prod.ext (measures g l p k) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply catchUp (j:=30) (g.low.later l) (fun n => (sampleAt v n).2.1) _ k (by omega)
    intro n
    dsimp only
    rw [a,Nat.add_assoc,a,sampleStep]
    rfl
  · apply catchUp (j:=118) (g.mid.later l) (fun n => (sampleAt v n).2.2.1) _ k (by omega)
    intro n
    dsimp only
    rw [d,Nat.add_assoc,d,sampleStep]
    rfl
  apply catchUp (j:=214124) (g.top.later l) (fun n => (sampleAt v n).2.2.2) _ k b
  intro n
  dsimp only
  rw [e,Nat.add_assoc,e,sampleStep]
  rfl

theorem literal (g : Board x s) (l : s≤u) (p : u%4=0) (k : Nat) :
    (fun n => frame x (u+31+32*k+n))=line (frame x u).1 := by
  funext n
  rw [show u+31+32*k+n=u+(31+n+32*k) by omega,
    synchronized g l p _ (by omega),sampleCycle]
  rfl

end Rule30.WriteChain.Select.Bank.Relay
