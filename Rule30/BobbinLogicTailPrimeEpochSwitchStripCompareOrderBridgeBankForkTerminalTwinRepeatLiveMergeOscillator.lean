import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeDrive

/-! In addition to choosing the two addresses, the computed
gate is a permanent period-doubling register. Every cell to
its west repeats in two visits. The gate complements in that
time and repeats in four visits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge
open Carrier (ray Agree)
open Clock (Returns)

def half := span*2

variable (a b c d : Bool) (e : Row)

theorem sourceCycle (c d : Bool) (e : Row) (t : Nat) :
    Returns (pins c d e) 58272 t half := by
  have g : Agree 58272 (pins c d e) (initial wave false) :=
    fun i h => by rw [pins,if_pos h]
  intro i l
  let k := (58272-i).toNat
  have w : (58272:Int)-↑k=i := by unfold k;omega
  have v := congrArg Prod.snd (prior cycle k t)
  rw [g.after _ _ l,g.after _ _ l,←w,source,source]
  exact v

theorem passive : Returns (four a b c d e) 58286 span half := by
  intro i h
  by_cases g : i≤58272
  · have u : 7056≤span := by rw [duration];decide
    rw [lowerAt a b c d e e _ (by omega) _ (by omega),lowerAt a b c d e e span u _ (by omega)]
    exact sourceCycle _ _ _ _ _ g
  have first := ready a b c d e 0 i (by omega) (by omega)
  have third := ready a b c d e 2 i (by omega) (by omega)
  have s := third.trans ((samePrefix (stored (bit a b c d) 2) i h).symm.trans (samePrefix (stored (bit a b c d) 0) i h))
  rw [board,show span*(2+1)=span+half by unfold half;omega] at s
  rw [board,Nat.mul_one] at first
  exact s.trans first.symm

theorem first : ray (four a b c d e) span 58287=bit a b c d :=
  read (ready a b c d e 0)

theorem third : ray (four a b c d e) (span+half) 58287=(!bit a b c d) := by
  have h := read (ready a b c d e 2)
  rw [board,show span*(2+1)=span+half by unfold half;omega] at h
  exact h

theorem full : Returns (four a b c d e) 58287 span (half+half) := by
  have h := read (ready a b c d e 4)
  rw [board,show span*(4+1)=span+(half+half) by unfold half;omega] at h
  have g := (passive a b c d e).times 2
  rw [Nat.mul_two] at g
  exact g.extend (h.trans (first _ _ _ _ _).symm)

theorem flip (t : Nat) (l : span≤t) :
    ray (four a b c d e) (t+half) 58287=(!ray (four a b c d e) t 58287) := by
  apply (show ∀x y : Bool,x≠y → x=(!y) by decide) _ _
  intro bad
  have g := ((passive a b c d e).later l).extend bad
  have v := full a b c d e
  have large : t≤span+(half+half)*t := by
    have h := Nat.mul_le_mul_right t (show 1≤half+half by rw [half,duration];decide)
    omega
  have h := g.later large 58287 (by decide)
  rw [show span+(half+half)*t+half=span+half+(half+half)*t by omega,
    (v.later (Nat.le_add_right span half)).times t _ (by decide),v.times t _ (by decide),
    third,first] at h
  exact (show ∀z : Bool,(!z)≠z by decide) _ h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge
