import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcGate

/-! Find a joint gate by inspecting just the fixed reference orbit.
The search is bounded by the half-period of the receiving rank. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (sample)
open Rail (Pair)
open Trio (bit)

def check (x : Row) (i j p d t : Nat) :=
  let gate := fun r => sample x r (↑j-2)
  let control := (gate (t+d) ^^ gate (t+d+p)) ^^
    (gate (t+d+(p+p)) ^^ gate (t+d+(p+p)+p))
  (sample x t i ^^ sample x (t+p) i) && control

def firstGate (x : Row) (i j p d t : Nat) : Nat → Nat
  | 0 => t
  | k+1 => if check x i j p d t then t else firstGate x i j p d (t+1) k

def distance (i j : Nat) := (j-i-2)/2

variable {x : Row} {i j p d t s h k : Nat}

theorem check_eq (x : Row) (i j p d t : Nat) : check x i j p d t=true ↔ cross x i j p d t := by
  simp only [check,Carrier.sample_eq,Bool.and_eq_true,cross,gap,bit,parity,source]

private theorem find (e : ∃v : Nat,t≤v ∧ v<t+k ∧ cross x i j p d v) :
    let u := firstGate x i j p d t k
    t≤u ∧ u<t+k ∧ cross x i j p d u := by
  induction k generalizing t with
  | zero => obtain ⟨v,b,r,_⟩ := e;omega
  | succ k ih =>
    dsimp only
    rw [firstGate]
    split
    · exact ⟨Nat.le_refl _,by omega,(check_eq _ _ _ _ _ _).mp (by assumption)⟩
    rename_i a
    obtain ⟨v,b,r,g⟩ := e
    have z : t≠v := by rintro rfl;exact a ((check_eq _ _ _ _ _ _).mpr g)
    obtain ⟨y,m,l⟩ := ih (t:=t+1) ⟨v,by omega,by omega,g⟩
    exact ⟨by omega,by omega,l⟩

theorem chosen (a : Pair x s i j (p+p) h) (l : s≤t) :
    let d := distance i j
    let u := firstGate x i j p d t h
    t≤u ∧ u<t+h ∧ ∃f r w : Bool,Table x i j p h d u f r w (bit x i u) := by
  obtain ⟨v,z,g⟩ := find (existsCross a l (distance i j))
  have b := spare a
  have m : normal i j (distance i j) := by unfold normal distance;omega
  exact ⟨v,z,circuit a (Nat.le_trans l v) m g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
