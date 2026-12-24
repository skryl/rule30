import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWait

/-! After any wait through tick T, every later observation
through T agrees with the corresponding observation from
the blank controller. This holds for the full eastern region. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait
open Carrier (ray)

def modulus (t : Nat) := 2^(count false false t)

theorem zero (n t : Nat) : Long seed n t ↔ n%modulus t=0 := by
  have f := window false false n 0 t
  rw [Nat.zero_mod] at f
  refine Iff.trans ?_ f
  have g (i : Nat) :
      sample false false 0 i (-26)=true ∧ sample false false 0 i (-25)=true := by
    rw [sample,sample,Depth.site,Depth.site,epoch,Nat.mul_zero,Bridge.zero]
    exact trace false false i
  unfold Both
  simp only [(g _).1,(g _).2]
  simp only [sample,Depth.site,Bool.and_eq_true,Long,Quiet,
    entry,seed,watch]

variable {z : Row} {s t : Nat}

theorem joint (z : Row) (s n : Nat) :
    entry z (s+n)=Bridge.east (entry z s) (8192*n) := by
  rw [entry,entry,epoch,epoch,Bridge.add,Nat.mul_add]

theorem after (h : Controller z) (f : Long z s t) (n : Nat) :
    Match (entry z (s+n)) (entry seed n) (atDepth (2*t+1)) := by
  rw [joint]
  exact carried ((long h _).mp f) (8192*n)

theorem commonTrace (h : Controller z) (f : Long z s t)
    (n i : Nat) (l : i≤t) (j : Int) (r : -26≤j) :
    ray (entry z (s+n)) i j=sample false false n i j := by
  rw [sample,Depth.site]
  exact Pin.ahead (after h f n) _ _ (by unfold atDepth;omega)

theorem schedule (h : Controller z) (f : Long z s t) (n : Nat) :
    Long z (s+n) t ↔ n%modulus t=0 := by
  rw [← zero]
  have g (i : Nat) (l : i≤t) : watch (entry z (s+n)) i=watch (entry seed n) i := by
    rw [watch,watch,Pin.ahead (after h f n) _ _ (by unfold atDepth;omega),
      Pin.ahead (after h f n) _ _ (by unfold atDepth;omega)]
  exact ⟨fun a i l => (g i l).symm.trans (a i l),fun a i l => (g i l).trans (a i l)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait
