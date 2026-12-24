import Rule30.CouplerStripeSelectBankDispatchBelow

/-! A high input resets the mode within one half-period. A
finite scan driven only by the lower word therefore predicts all
later marker dates, without the old bit or the eastern suffix. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank
  (installed tap phase follows)

attribute [local irreducible] Carrier.ray

def drive := Strip.Head.Train.Compare.Order.Bridge.Bank.pulse

def predict (s i : Nat) (w : Word) : Nat → Bool
  | 0 => false
  | k+1 => (!predict s i w k && !drive s i w k)

variable {x : Row} {s i u : Nat} {w z : Word} {q : Bool}

theorem depends (e : ∀j,j<i → w j=z j) (u : Nat) :
    predict s i w u=predict s i z u := by
  have k : phase s i w=phase s i z := by
    rw [phase,phase,Strip.Head.Train.Compare.Order.Bridge.Bank.dependsOn _ _ w z i e]
  induction u with
  | zero => rfl
  | succ u ih => rw [predict,predict,ih,drive,Strip.Head.Train.Compare.Order.Bridge.Bank.pulse,
    Strip.Head.Train.Compare.Order.Bridge.Bank.pulse,k]

theorem predicts (h : installed x s i w q) (l : interval i≤u) :
    Relay.mode x (tap i) (s+u)=predict s i w u := by
  have g : Quartet.Source x s (tap i) (interval i) := (Quartet.installedEngine h).source
  obtain ⟨t,a,b,c⟩ := Relay.high g
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le a
  have m (k : Nat) : Relay.feed x (s+k) (tap i)=drive s i w k :=
    follows h k _ (by omega)
  have p : v+1≤u := by omega
  clear l
  induction p with
  | refl =>
    rw [←Nat.add_assoc,Relay.modeStep g (by omega),predict,←m,c]
    simp
  | step a ih =>
    rw [Nat.succ_eq_add_one,←Nat.add_assoc,Relay.modeStep g (by omega),m,ih,predict]

theorem mark (h : installed x s i w q) (l : interval i≤u) :
    Cascade.Stamp x (tap i) (s+(u+1)) ↔ predict s i w u=true := by
  rw [←Nat.add_assoc,Cascade.actual (Quartet.installedEngine h).source (by omega),
    ←Relay.marker,predicts h l]

end Rule30.WriteChain.Select.Bank.Dispatch
