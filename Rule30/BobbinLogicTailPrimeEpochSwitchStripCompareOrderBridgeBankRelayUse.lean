import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayJoint

/-! The joint decisions are the two-site controls of actual writes.
The schedule and gate are shared across all four input pairs. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
open Carrier (ray)

def visit (t n : Nat) (w : Nat → Bool) (k : Nat) :=
  t+(Shield.delay (n+1)+offset t n w+Shield.period (n+1)*k)

def active (x : Row) (t n : Nat) (w : Nat → Bool) (q r : Bool) :=
  ∀k : Nat,
    let u := visit t n w k
    let j := Shield.gate (n+1)
    ray x u (↑j-1)=false ∧ source x u j=combine t n w q r ∧
      ray x (u+1) j=(ray x u j ^^ combine t n w q r)

theorem use {x : Row} {t n : Nat} {w : Nat → Bool} {q r : Bool}
    (h : installed x t (n+1) (slot w n q) r) : active x t n w q r := by
  intro k
  dsimp only
  have f : source x (visit t n w k) (Shield.gate (n+1))=combine t n w q r :=
    Shield.actual h (offset t n w) k
  have z : ray x (visit t n w k) (↑(Shield.gate (n+1))-1)=false := by
    rw [show (↑(Shield.gate (n+1)):Int)-1=↑(Shield.stop (n+1)) by unfold Shield.gate;omega]
    exact Shield.locked h (by omega)
  refine ⟨z,f,?_⟩
  rw [Carrier.advance,z,localRule,Bool.false_or,Bool.xor_comm,←f]
  rfl

theorem schedule (t n : Nat) (w : Nat → Bool) (k : Nat) :
    visit t n w (k+1)=visit t n w k+Shield.period (n+1) := by
  rw [visit,visit,Nat.mul_succ]
  omega

theorem physical (d n : Nat) (w : Nat → Bool) :
    let t := (Deep.path Deep.origin d).time
    joint (combine t n w) ∧
    ∀q r : Bool,
      let x := deepRow d (n+1) (slot w n q) r
      (∀i : Nat,i<n → record x t i=w i) ∧
      record x t n=q ∧ record x t (n+1)=r ∧ active x t n w q r := by
  refine ⟨usesBoth _ _ _,?_⟩
  intro q r
  have a := recovered d (n+1) (slot w n q) r
  have b := lower a n (by omega)
  rw [slot,if_neg (Nat.lt_irrefl n)] at b
  refine ⟨?_,b,a.2.1,use a⟩
  intro i l
  have z := lower a i (by omega)
  rw [slot,if_pos l] at z
  exact z

def countInput (a b d n : Nat) (w : Nat → Bool) (q r : Bool) :=
  if r then compare a b d (n+1) (slot w n q) else compare b a d (n+1) (slot w n q)

theorem comparedPair (a b : Nat) (l : a<b) (d n : Nat) (w : Nat → Bool) :
    let t := (route (clockPort a b) d).time
    joint (combine t n w) ∧
    ∀q r : Bool,
      let x := countInput a b d n w q r
      record x t n=q ∧ record x t (n+1)=r ∧ active x t n w q r := by
  refine ⟨usesBoth _ _ _,?_⟩
  intro q r
  have g : installed (countInput a b d n w q r) (route (clockPort a b) d).time
      (n+1) (slot w n q) r := by
    cases r with
    | true =>
      have h := compared a b d (n+1) (slot w n q)
      rw [decide_eq_true (by omega)] at h
      exact h
    | false =>
      have h := compared b a d (n+1) (slot w n q)
      rw [decide_eq_false (by omega),show clockPort b a=clockPort a b from samePort b a] at h
      exact h
  have h := lower g n (by omega)
  rw [slot,if_neg (Nat.lt_irrefl n)] at h
  exact ⟨h,g.2.1,use g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
