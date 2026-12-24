import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatOperand

/-! An explicit cyclic switch. It returns to both physical
addresses arbitrarily late, following an initial read of two
independent pins. The short address is used twice in succession
without refreshing its operand from outside the computation. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
open Carrier (ray)

def alternating (n : Nat) : Command :=
  if n%4=1 then some true else if n%4=3 then some false else none

def selectAt (x : Row) (n j : Nat) :=
  (∀i : Nat,58287≤i → i<j → ray (release x n) (delay 0+16) i=ray (release x n) (delay 0) i) ∧
  ray (release x n) (delay 0+16) j=(!ray (release x n) (delay 0) j)

theorem alternates (n : Nat) : alternating (n+4)=alternating n := by
  simp only [alternating,show (n+4)%4=n%4 by omega]

theorem fixed :
    ∃u v : Nat,0<v ∧ u+v≤2^(2*(span*4)) ∧ ∀q d : Bool,∀j : Int,j≤58272-↑u →
      seed alternating q d (j-↑v)=seed alternating q d j :=
  common (by decide : 0<4) alternates

theorem sequence (n : Nat) (q : Bool) :
    result alternating q (4*n+2)=true ∧ result alternating q (4*n+3)=true ∧
    result alternating q (4*n+4)=false ∧ result alternating q (4*n+5)=false := by
  have f : alternating (4*n+1)=some true := by
    rw [alternating,if_pos (by omega)]
  have g : alternating (4*n+2)=none := by
    rw [alternating,if_neg (by omega),if_neg (by omega)]
  have h : alternating (4*n+3)=some false := by
    rw [alternating,if_neg (by omega),if_pos (by omega)]
  have i : alternating (4*n+4)=none := by
    rw [alternating,if_neg (by omega),if_neg (by omega)]
  have a : result alternating q (4*n+2)=true := (result.eq_2 _ _ _).trans (by rw [f];rfl)
  have b : result alternating q (4*n+3)=true := (result.eq_2 _ _ _).trans (by rw [g,a];rfl)
  have c : result alternating q (4*n+4)=false := (result.eq_2 _ _ _).trans (by rw [h];rfl)
  have d : result alternating q (4*n+5)=false := (result.eq_2 _ _ _).trans (by rw [i,c];rfl)
  exact ⟨a,b,c,d⟩

variable {x : Row} {q d : Bool} {p : Program} {k n : Nat}

theorem selection (v : Visit x p q n) : selectAt x n (dest (result p q (n+1))) :=
  firstFlip v.dwell

theorem reused (v : Visit x p q n) (e : result p q (n+1)=false)
    (s : receives (board x (n+1)) none) : board x (n+2) 87867=board x (n+1) 87867 := by
  have w := v.dwell
  have h := v.ready
  rw [e,release_eq] at w
  rw [e] at h
  have a : deposit (board x (n+1)) (board x (n+1) 87867) := by
    rw [again]
    exact released w
  rw [again x (n+1)]
  exact unchanged h a s

theorem switches (q d : Bool) (n : Nat) :
    let x := seed alternating q d
    selectAt x (4*n+1) 229338 ∧ selectAt x (4*n+2) 229338 ∧
    selectAt x (4*n+3) 87867 ∧ selectAt x (4*n+4) 87867 ∧
    board x (4*n+5) 87867=board x (4*n+4) 87867 := by
  obtain ⟨a,b,c,f⟩ := sequence n q
  have r := orbit alternating q d (4*n+3)
  have g (j : Nat) (z : Bool) (e : result alternating q (j+1)=z) :
      selectAt (seed alternating q d) j (dest z) := by
    rw [←e]
    exact selection (orbit _ _ _ _)
  refine ⟨g _ _ a,g _ _ b,g _ _ c,g _ _ f,reused r c ?_⟩
  have i : alternating (4*n+4)=none := by
    rw [alternating,if_neg (by omega),if_neg (by omega)]
  rw [←i]
  exact receiving (k:=4*n+5) (fun t _ => generated _ _ _ t) (Nat.lt_succ_self _)

theorem initialTest (q d : Bool) :
    let x := seed alternating q d
    ray x (observe+1) 87867=((!q) && !d) ∧
    ray x (observe+2) 87867=((!q) && d) ∧
    ray x span 87867=((!q) && d) := by
  obtain ⟨a,b⟩ := placed alternating q d
  refine interaction a b (fun t l => ?_)
  have h := readSignal alternating 0 t l
  rw [Nat.mul_zero,Nat.zero_add] at h
  exact (generated _ _ _ _).trans h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
