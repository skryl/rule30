import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeUse
import Rule30.Clock

/-! A permanent one-site discrepancy from the period-28 carrier
also generates an unbounded clock. The standard 4^p bound still
works, because one additional backward traversal of the carrier's
period compares the defect with its own background value. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
open Carrier (Agree ray background)
open Clock (Returns bound)

def splitAtOne (x : Row) := Agree 0 x background ∧ x 1≠background 1

def seed : Row := fun j => if j≤0 then background j else false

theorem defect : splitAtOne seed := by
  constructor
  · intro j l
    rw [seed,if_pos l]
  decide

theorem stays {x : Row} (h : splitAtOne x) (n : Nat) :
    ray x n 1≠ray background n 1 := by
  intro v
  have f := Carrier.signal h.1 n
  rw [v,Bool.xor_self] at f
  exact h.2 ((show ∀a b : Bool,false=(a ^^ b) → a=b by decide) _ _ f)

def twins (x : Row) (i j : Int) :=
  ∀t : Nat,ray x t (i-1)=ray x t (j-1) ∧ ray x t i=ray x t j

theorem twins.back {x : Row} {i j : Int} (e : twins x i j) :
    twins x (i-1) (j-1) := by
  intro t
  have g := (e (t+1)).2
  rw [Carrier.advance,Carrier.advance,(e t).1,(e t).2,localRule,localRule,
    Bool.xor_left_inj] at g
  rw [show i-1-1=i-2 by omega,show j-1-1=j-2 by omega]
  exact ⟨g,(e t).1⟩

theorem twins.retreat {x : Row} {i j : Int} (e : twins x i j) (n : Nat) :
    twins x (i-↑n) (j-↑n) := by
  induction n with
  | zero => simpa only [Int.natCast_zero,Int.sub_zero] using e
  | succ n ih =>
    rw [show i-↑(n+1:Nat)=i-↑n-1 by omega,show j-↑(n+1:Nat)=j-↑n-1 by omega]
    exact ih.back

theorem apart {x : Row} (h : splitAtOne x) (n : Nat) {i j : Nat} (l : i<j) :
    ¬twins (ray x n) i j := by
  intro e
  have a := ((e.retreat (j-1)) 0).2
  have b := ((e.retreat (j+27)) 0).2
  have z : ray (ray x n) 0=ray x n := by funext k;simp [ray,Rule30.run]
  rw [z,show (↑j:Int)-↑(j-1:Nat)=1 by omega,h.1.after n _ (by omega)] at a
  rw [z,h.1.after n _ (by omega),h.1.after n _ (by omega),
    Carrier.periodic n _ ((↑i:Int)-↑(j-1:Nat)) (by omega),
    Carrier.periodic n ((↑j:Int)-↑(j+27:Nat)) 1 (by omega)] at b
  exact stays h n (a.symm.trans b)

private def code (x : Row) (p i : Nat) :=
  Plan.Packed.pack (fun k => if k<p then ray x k (↑i-1) else ray x (k-p) i) (2*p)

theorem noReturn {x : Row} (h : splitAtOne x) {p : Nat} (hp : 0<p) (s : Nat) :
    ¬Returns x (bound p) s p := by
  intro r
  let y := ray x s
  have per (t : Nat) (k : Int) (l : k≤bound p) : ray y (t+p) k=ray y t k := by
    unfold y
    rw [←Carrier.add,←Carrier.add,←Nat.add_assoc]
    exact r.later (Nat.le_add_right s t) _ l
  obtain ⟨a,b,l,u,e⟩ := Cascade.duplicate (bound p) (code y p)
    (fun _ => Plan.Packed.pack_lt _ _)
  apply apart h s l
  change twins y a b
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t<p
    · have lo := congrArg (fun v : Nat => v.testBit t) e
      have hi := congrArg (fun v : Nat => v.testBit (t+p)) e
      simp [code,Plan.Packed.pack_bit,small,show t<2*p by omega,show t+p<2*p by omega,
        show ¬t+p<p by omega] at lo hi
      exact ⟨lo,hi⟩
    have g := ih (t-p) (by omega)
    rw [show t=t-p+p by omega,per _ _ (by omega),per _ _ (by omega),
      per _ _ (by omega),per _ _ (by omega)]
    exact g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
