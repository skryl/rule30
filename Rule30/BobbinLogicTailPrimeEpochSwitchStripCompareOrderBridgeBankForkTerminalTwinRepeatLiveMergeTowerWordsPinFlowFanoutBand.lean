import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanout

/-! Count at most one fresh operation per five-cell band
per tick. The spacings allow completely disjoint three-cell
neighbourhoods for any choices in different bands. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
open Carrier (ray)

def fired (x y : Row) (i : Int) (t : Nat) :=
  fresh x y t i ∨ fresh x y t (i+1) ∨ fresh x y t (i+2) ∨
    fresh x y t (i+3) ∨ fresh x y t (i+4)

instance (x y : Row) (i : Int) (t : Nat) : Decidable (fired x y i t) := by
  unfold fired fresh
  infer_instance

def event (x y : Row) (i : Int) (t : Nat) := if fired x y i t then 1 else 0

def hits (x y : Row) (i : Int) (s u : Nat) :=
  total u (fun t => event x y i (s+t))

variable {x y : Row} {i h : Int} {t s u k : Nat}

theorem all (x y : Row) (i : Int) (t : Nat) :
    event x y i t=1 ↔ ∃j : Int,i≤j ∧ j≤i+4 ∧ fresh x y t j := by
  have q : event x y i t=1 ↔ fired x y i t := by unfold event;split <;> simp_all
  rw [q]
  simp only [fired]
  constructor
  · rintro (a|a|a|a|a)
    · exact ⟨i,by omega,by omega,a⟩
    · exact ⟨i+1,by omega,by omega,a⟩
    · exact ⟨i+2,by omega,by omega,a⟩
    · exact ⟨i+3,by omega,by omega,a⟩
    exact ⟨i+4,by omega,by omega,a⟩
  rintro ⟨j,l,r,e⟩
  have d : j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl <;> simp [e]

theorem combine (x y : Row) (i : Int) (s u v : Nat) :
    hits x y i s (u+v)=hits x y i s u+hits x y i (s+u) v := by
  simp only [hits,splitAt u v,Nat.add_assoc]

theorem visit (p : Source x y h s k) (l : s≤t) (d : Nat) (g : delay k d≤u) :
    1≤hits x y (h+↑d) t u := by
  obtain ⟨a,b,c,f⟩ := frequent p l d
  have e : event x y (h+↑d) (t+(a-t))=1 := by
    rw [Nat.add_sub_of_le b]
    exact (all _ _ _ _).mpr f
  exact Nat.le_trans (Nat.le_of_eq e.symm) (included
    (n:=u) (i:=a-t) (fun v => event x y (h+↑d) (t+v)) (by omega))

theorem visits (p : Source x y h s k) (l : s≤t) (d : Nat) (g : delay k d≤u) (n : Nat) :
    n≤hits x y (h+↑d) t (u*n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.mul_succ,combine]
    exact Nat.add_le_add ih (visit p (by omega) d g)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
