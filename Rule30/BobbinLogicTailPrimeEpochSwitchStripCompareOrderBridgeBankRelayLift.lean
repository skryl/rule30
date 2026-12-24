import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelay

/-! No action at a contact is needed to form the next installation.
The guard clears, then an ordinary high on the target turns on its
eastern neighbour permanently. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
open Carrier (ray)
open Shield (align delay)

variable {x : Row} {t n u : Nat} {w : Nat → Bool} {q : Bool}

def warm (n : Nat) := delay n+Shield.period n+1

theorem rise (h : installed x t n w q) (l : delay n≤u) :
    ray x (t+(u+1)) (↑(Shield.gate n)+1)=
      (ray x (t+u) (Shield.gate n) || ray x (t+u) (↑(Shield.gate n)+1)) := by
  rw [←Nat.add_assoc,Carrier.advance,
    show (↑(Shield.gate n):Int)+1-2=↑(Shield.stop n) by unfold Shield.gate;omega,
    Int.add_sub_cancel,Shield.locked h l,localRule,Bool.false_xor]

theorem staysOn (h : installed x t n w q) (l : delay n≤u)
    (b : ray x (t+u) (Shield.gate n)=true) (v : Nat) (a : u+1≤v) :
    ray x (t+v) (↑(Shield.gate n)+1)=true := by
  induction a with
  | refl => rw [rise h l,b,Bool.true_or]
  | step a ih =>
    rename_i v
    rw [rise h (u:=v) (Nat.le_trans (Nat.le.step l) a),ih,Bool.or_true]

theorem activated (h : installed x t n w q) (e : Shield.gate n=tap (n+1))
    (l : warm n≤u) : ray x (t+u) (↑(Shield.gate n)+1)=true := by
  unfold warm at l
  cases b : ray x (t+delay n) (Shield.gate n) with
  | true => exact staysOn h (Nat.le_refl _) b _ (by omega)
  | false =>
    have g := Shield.alternating h e (Nat.le_refl _)
    rw [b] at g
    exact staysOn h (by omega) g _ l

theorem lift (h : installed x t n w q) (e : Shield.gate n=tap (n+1)) (l : warm n≤u) :
    installed x (t+u) (n+1) (record x (t+u)) (ray x (t+u) (Shield.gate n)) := by
  have a := activated h e l
  rw [e] at a
  unfold warm at l
  have g := Shield.reached (Shield.start h) (u:=u) (by omega)
  have v : (↑(tap (n+1)):Int)-1=↑(Shield.stop n) := by rw [←e,Shield.gate];omega
  refine ⟨?_,by rw [e],a⟩
  apply canonical (a:=align t n w q+u)
  · have c := register t n w q
    omega
  · change Shield.waitAt n≤align t n w q+u
    unfold delay at l
    omega
  rw [v]
  exact g

theorem second (h : installed x t 0 w q) (l : 1641≤u) :
    installed x (t+u) 1 (record x (t+u)) (ray x (t+u) 118) := by
  have b : warm 0=1641 := by rw [warm,Shield.firstDelay];rfl
  have g := lift h (Shield.firstGate.trans Shield.secondRank.symm) (u:=u) (by omega)
  rwa [Shield.firstGate] at g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
