import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotGap

/-! If there is a gap after a generated depth, one
comparison at that depth decides whether the next address
is ever reached, even before the selected launch. If reached
it is the largest address in the entire trajectory. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot

variable {i s : Nat} {z : Row}

theorem beyond (a : rankDepth i+1<rankDepth (i+1)) :
    Next (rankDepth i+1) (i+1) := by
  refine ⟨a,fun j l => ?_⟩
  have g := (follows i).prior j l
  omega

theorem notRank (a : rankDepth i+1<rankDepth (i+1)) : Missing (rankDepth i+1) := by
  intro j e
  by_cases l : j<i+1
  · have g := (follows i).prior j l
    omega
  by_cases q : j=i+1
  · subst j;omega
  have g : rankDepth (i+1)<rankDepth j := increase false false (by omega)
  omega

theorem opposite {n : Nat} (i : Nat) (q : (n+2^i)%2^(i+1)=s%2^(i+1)) :
    (s+2^i)%2^(i+1)=n%2^(i+1) := by
  calc
    _ = (n+2^i+2^i)%2^(i+1) := by
      rw [Nat.add_mod s,← q,← Nat.add_mod]
    _ = _ := by
      rw [Nat.add_assoc,show 2^i+2^i=2^(i+1) by rw [Nat.pow_succ,Nat.mul_two],
        Nat.add_mod_right]

theorem atHalf (h : Controller z) (m : Mark (entry z s) (rankDepth i))
    (a : rankDepth i+1<rankDepth (i+1)) (v : Visit z (rankDepth i+1)) :
    Mark (entry z (s+2^i)) (rankDepth i+1) := by
  obtain ⟨_,_,p⟩ := together h (follows i) ⟨s,m⟩
  obtain ⟨_,_,f⟩ := together h (beyond a) v
  obtain ⟨n,b⟩ := v
  have g := lowAt (returnAt h n) b (i:=i) (by omega) 0
  rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one,Orbit.sum] at g
  exact (f _).mpr ((opposite i (((p _).mp g).trans ((p _).mp m).symm)).trans ((f _).mp b))

theorem terminal (h : Controller z) (m : Mark (entry z s) (rankDepth i))
    (a : rankDepth i+1<rankDepth (i+1)) :
    Visit z (rankDepth i+1) ↔
      comparison (entry z s) (rankDepth i)≠polarity (period i) (rankDepth i) := by
  rw [← chooses (returnAt h _) m (rank false false i).2.2,← Input.add]
  exact ⟨atHalf h m a,fun f => ⟨_,f⟩⟩

theorem selectsCap (h : Controller z) (m : Mark (entry z s) (rankDepth i))
    (a : rankDepth i+1<rankDepth (i+1))
    (b : comparison (entry z s) (rankDepth i)≠polarity (period i) (rankDepth i))
    (e : Nat) :
    Visit z e ↔ e=rankDepth i+1 ∨ (e<rankDepth i+1 ∧ ∃k : Nat,rankDepth k=e) :=
  listBounded h ((terminal h m a).mpr b) (notRank a) e

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot
