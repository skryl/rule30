import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchEvent

/-! The first low pair identifies a generated record with
no depth argument. If both cells are low, use the eastern one. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch
open Carrier (ray)

def pick (s t : Nat) : Int := if tap s t (-25) then -26 else -25

def distance (s t : Nat) := 2*t-(if tap s t (-25) then 0 else 1)

def readAt (s d : Nat) := Rule30.run seed s (↑s+atDepth d)

def target (s t : Nat) := ↑s+pick s t-↑t

theorem asRay (k n t : Nat) (j : Int) :
    tap (beginAt k n) t j=ray (epoch seed (period k) (2*n+1)) t j :=
  Depth.site _ _ _ _ _

theorem indicator (k n : Nat) :
    tap (beginAt k n) (duration k) (-25)=(!value (depth false false k)) := by
  have r := (rank false false k).2.2
  rw [asRay,duration,time,seed]
  rcases near (depth false false k) with e|e
  · have g := aligned (depth false false k)
    have f : value (depth false false k)=false := by
      unfold value;unfold sensor at e
      exact decide_eq_false (by omega)
    rw [Pin.ahead (matchEpoch r _) _ _ (by omega),(trace false false _).2,f]
    rfl
  have g := drop r n
  rw [e] at g
  have f : value (depth false false k)=true := by
    unfold value;unfold sensor at e
    exact decide_eq_true (by omega)
  rw [g,f];rfl

theorem selected (k n : Nat) :
    pick (beginAt k n) (duration k)=site false false k ∧
    distance (beginAt k n) (duration k)=depth false false k := by
  rw [pick,distance,indicator]
  unfold site duration time sensor lag value
  by_cases f : depth false false k%2=1
  · rw [decide_eq_true f];simp;omega
  rw [decide_eq_false f];simp;omega

theorem nearest {s t : Nat} (h : Event s t) :
    0<distance s t ∧ readAt s (distance s t)=true ∧
      ∀d : Nat,0<d → d<distance s t → readAt s d=false := by
  obtain ⟨k,n,rfl,rfl⟩ := (classify _ _).mp h
  rw [(selected k n).2]
  have r := (rank false false k).2.2
  refine ⟨r.pos,?_,?_⟩
  · rw [readAt,← Bridge.site];exact odd r n
  intro d l g
  rw [readAt,← Bridge.site,beginAt]
  have u := matchEpoch r (2*n+1) (atDepth d) (by unfold atDepth;omega)
  exact u.trans (west false false _ (by unfold atDepth;omega))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch
