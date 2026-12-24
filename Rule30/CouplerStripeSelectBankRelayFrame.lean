import Rule30.CouplerStripeSelectBankRelayBoard
import Rule30.CouplerStripeSelectBankRelayLock

/-! A ray flip is exactly its incoming pulse. Consequently
the six physical readings obey the finite table recurrence. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Rule30.WriteChain.Bank.ClockLoad (digits tick Three)

def frame (x : Row) (u : Nat) : State :=
  (digits (ray x u),mode x 30 u,mode x 118 u,mode x 214124 u)

variable {x : Row} {s u j h : Nat}

theorem toggled (g : Source x s j h) (l : s≤u) :
    feed x u j=(ray x u j ^^ ray x (u+1) j) := by
  rw [Carrier.advance,g.zero _ l,localRule,Bool.false_or]
  exact (show ∀a b : Bool,a=(b ^^ (a ^^ b)) by decide) _ _

theorem flipped (g : Source x s j h) (l : s≤u) :
    mode x j (u+1)=flip (mode x j u) (ray x u j) (ray x (u+1) j) := by
  rw [modeStep g l,toggled g l]
  rfl

theorem stepBoard (g : Board x s) (l : s≤u) :
    frame x (u+1)=move (u%4) (frame x u) := by
  have e := (g.clock _ l).1
  rw [←Carrier.add] at e
  rw [frame,move,frame]
  dsimp only
  rw [←e,flipped (j:=30) g.low l,flipped (j:=118) g.mid l,flipped (j:=214124) g.top l]
  rfl

theorem measures (g : Board x s) (l : s≤u) (p : u%4=0) (k : Nat) :
    (frame x (u+k)).1=(sampleAt (frame x u).1 k).1 := by
  induction k with
  | zero => exact (starting _).symm
  | succ k ih =>
    rw [←Nat.add_assoc,stepBoard g (by omega),sampleStep]
    change tick ((u+k)%4) (frame x (u+k)).1=tick (k%4) (sampleAt (frame x u).1 k).1
    rw [ih,show (u+k)%4=k%4 by omega]

theorem catchUp (g : Source x u j h) (v : Nat → Bool)
    (e : ∀k,v (k+1)=flip (v k) (ray x (u+k) j) (ray x (u+k+1) j))
    (k : Nat) (l : h≤k) : mode x j (u+k)=v k := by
  obtain ⟨a,b,c,d⟩ := high g
  let n := a-u
  have r : n+1≤k := by unfold n;omega
  clear l
  induction r with
  | refl =>
    have f : feed x (u+n) j=true := by rwa [show u+n=a by unfold n;omega]
    rw [←Nat.add_assoc,modeStep g (by omega),f,e,flip,←toggled g (by omega),f]
    simp
  | step r ih =>
    rw [Nat.succ_eq_add_one,←Nat.add_assoc,flipped g (by omega),e,ih]

end Rule30.WriteChain.Select.Bank.Relay
