import Rule30.CouplerStripeBankQueryLiteral

/-! An exact flag on the first tick and a later controlled selection between the register signal and the request. Every even turn from the fourth on also sends the answer to the eastern neighbor. -/
namespace Rule30.WriteChain.Bank.Query
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (record)
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 1000000

variable {x y : Row} {t n : Nat} {w : Nat → Bool} {a h b u v r : Bool}

def visit (t n k : Nat) := t+span n*(4+2*k)

def select (p a h b : Bool) := if h || b then !a else p

theorem combine (p a h b : Bool) :
    (answer p a h b ^^ p)=select p a h b := by
  decide +revert

theorem output (c : At x t n w a h b) (k : Nat) :
    let s := visit t n k
    let j : Int := tap n
    let p := Degree.delta t n 0 1 w
    (∀i,i<n → ray x s (tap i)=w i) ∧
    ray x s (j-2)=p ∧ ray x s (j-1)=false ∧
    ray x s j=answer p a h b ∧ ray x s (j+1)=true ∧
    ray x (s+1) j=select p a h b ∧
    ray x (s+1) (j+2)=(!answer p a h b) := by
  dsimp only
  have z : installed x (visit t n k) n w (value t n w a h b) := even c k
  have e : visit t n k%4=t%4 := by
    rw [visit,span,Nat.mul_assoc]
    omega
  have d := Degree.write z (Nat.le_refl n)
  rw [Degree.equalPhase e,z.2.1,value,combine] at d
  refine ⟨lower z,d.2.1,d.1,z.2.1,z.2.2,d.2.2,?_⟩
  rw [Carrier.advance,Int.add_sub_cancel,
    show (↑(tap n):Int)+2-1=↑(tap n)+1 by omega,z.2.1,z.2.2,localRule,value]
  simp

theorem difference (c : At x t n w a h b) (d : At y t n w u v r)
    (s : Nat) (l : 2≤s) :
    (ray x (t+s) (tap n) ^^ ray y (t+s) (tap n))=
      (value t n w a h b ^^ value t n w u v r) := by
  obtain ⟨x',e⟩ := Shield.possible t n w (value t n w a h b)
  obtain ⟨y',f⟩ := Shield.possible t n w (value t n w u v r)
  rw [Carrier.add,Carrier.add,track (bind c e) l,track (bind d f) l,←Carrier.add,←Carrier.add]
  exact persist e f s

theorem retain (c : At x t n w a false false) (d : At y t n w a false true)
    (s : Nat) (l : 2≤s) :
    (ray x (t+s) (tap n) ^^ ray y (t+s) (tap n))=(a == Degree.delta t n 0 1 w) := by
  rw [difference c d s l]
  unfold value answer
  simp

end Rule30.WriteChain.Bank.Query
