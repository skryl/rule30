import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerRank

/-! Apply the growth theorem at the actual memory outlet of
the four-pin circuit. The change of coordinates simply names
the end of visit zero and the computed gate as the origin. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray Agree)

def origin (x : Row) := Order.shift (ray x span) 58287

def outlet (a b c d : Bool) (e : Row) := origin (four a b c d e)

theorem original (x : Row) (t : Nat) (j : Int) :
    ray (origin x) t j=ray x (span+t) (58287+j) := by
  rw [origin,Order.translate,Order.shift,←Carrier.add]

variable (a b c d : Bool) (e : Row)

theorem base : Base (outlet a b c d e) half := by
  refine ⟨by unfold half;rw [duration];decide,?_,?_⟩
  · intro i l
    rw [outlet,original,original,Nat.zero_add,Nat.add_zero]
    exact passive a b c d e _ (by omega)
  intro t
  rw [outlet,original,original,Int.add_zero,←Nat.add_assoc,Merge.flip _ _ _ _ _ _ (by omega)]

theorem initialBit :
    get (outlet a b c d e) half 0 0=ray (four a b c d e) 2544 58287 := by
  rw [get,outlet,rank,original,Nat.add_zero,Int.natCast_zero,Int.add_zero,computed]
  exact first a b c d e

theorem location (t n : Nat) :
    let x := four a b c d e
    let j : Int := 58287+↑(rank (outlet a b c d e) half n)
    get (outlet a b c d e) half t n=Rule30.run x (span+t) (j-↑(span+t:Nat)) :=
  original _ _ _

theorem infinite {i j : Nat} (l : i<j) :
    rank (outlet a b c d e) half i<rank (outlet a b c d e) half j :=
  higher (base _ _ _ _ _) l

theorem reads (t n : Nat) (g : age (outlet a b c d e) half n≤t) :
    let x := four a b c d e
    let j : Int := 58287+↑(rank (outlet a b c d e) half n)
    ray x (span+t) (j-1)=false ∧
    ray x (span+t+1) j=(ray x (span+t) (j-2) ^^ ray x (span+t) j) ∧
    ray x (span+t+width half n) j=(!ray x (span+t) j) := by
  have h := base a b c d e
  have s := silent h n g
  have v := physical h n g
  have f := doubled h n g
  simp only [get,outlet,original,←Nat.add_assoc,←Int.add_sub_assoc] at s v f
  exact ⟨s,v,f⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
