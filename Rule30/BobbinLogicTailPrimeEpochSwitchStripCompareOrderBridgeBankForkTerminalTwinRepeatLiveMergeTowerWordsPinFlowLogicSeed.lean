import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogic

/-! Seven cells on blank exteriors. Only literal sites 5 and
6 vary. Every cell at least four positions behind the right
light front depends only on the Boolean result. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
open Carrier (ray Agree)

def code (a b : Bool) := if a then (if b then 107 else 43) else if b then 75 else 11

def seed (a b : Bool) := tape (code a b)

def refRow (b : Bool) := seed false b

def toggle : Nat → Bool
  | 0 => false
  | t+1 => !toggle t

def edge (t : Nat) : Int := 2+2*↑t

theorem pins (a b : Bool) : seed a b 5=a ∧ seed a b 6=b := by
  cases a <;> cases b <;> decide

theorem west (a b : Bool) : Agree 4 (seed a b) (refRow false) := by
  have e : word (code a b) 0 5=word (code false false) 0 5 := by
    cases a <;> cases b <;> decide
  intro i h
  have v := Fork.same e i (by omega)
  simpa [ray,Rule30.run,seed,refRow] using v

theorem blank (a b : Bool) (i : Int) (e : i<0 ∨ 6<i) : seed a b i=false := by
  rw [seed,tape]
  split
  · rfl
  have v : code a b<2^7 := by cases a <;> cases b <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem free (a b : Bool) (i : Int) (l : i≠5) (r : i≠6) :
    seed a b i=refRow false i := by
  by_cases h : i≤4
  · exact west a b i h
  rw [refRow,blank _ _ _ (by omega),blank _ _ _ (by omega)]

theorem single (i : Int) (r : i≠6) : refRow false i=refRow true i := by
  by_cases h : i=5
  · subst i;decide
  exact (free false true i h r).symm

theorem shield (a b : Bool) (t : Nat) :
    shape (ray (seed a (a && b)) t) (edge t) a b (toggle t) := by
  induction t with
  | zero =>
    rw [show ray (seed a (a && b)) 0=seed a (a && b) by funext i;simp [ray,Rule30.run],
      shape,toggle,show edge 0=2 by decide]
    refine ⟨?_,?_,?_,?_,?_,fun i h => blank _ _ i (by omega)⟩
    all_goals cases a <;> cases b <;> decide
  | succ t ih =>
    rw [toggle,show edge (t+1)=edge t+2 by unfold edge;omega]
    exact nextShape ih

theorem stopped (a b : Bool) (t : Nat) :
    Agree (edge t) (ray (seed a (a && b)) t) (ray (refRow false) t) := by
  induction t with
  | zero =>
    intro i l
    have h := west a (a && b) i (by unfold edge at l;omega)
    simpa [ray,Rule30.run] using h
  | succ t ih =>
    rw [show edge (t+1)=edge t+2 by unfold edge;omega]
    exact step (shield a b t) (shield false false t) ih

theorem interior (a b : Bool) (t : Nat) :
    Agree (edge t) (ray (seed a b) t) (ray (refRow (q a b)) t) := by
  cases a
  · intro i _;rfl
  exact stopped true b t

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
