import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbit

/-! A positive event may depend on arbitrarily far western
data. Each occurrence only needs a finite witness. All
inputs with unbounded waits have the same such events. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Orbit
open Carrier (ray)

def Local (P : Row → Prop) := ∀x : Row,P x →
  ∃d : Nat,∀y : Row,Prefix y x d → P y

def Occurs (z : Row) (P : Row → Prop) := ∃n : Nat,P (entry z n)

def Recurs (z : Row) (P : Row → Prop) :=
  ∃n d : Nat,∀m : Nat,P (entry z (2^d*m+n))

variable {x y z : Row} {P : Row → Prop}

theorem future {d t : Nat} (f : Prefix x y (d+2*t))
    (n i : Nat) (l : i≤t) (j : Int) (v : atDepth d≤j) :
    ray (entry x n) i j=ray (entry y n) i j :=
  Pin.ahead (carry f n) _ _ (by unfold atDepth at *;omega)

theorem shifted (h : Controller z) (g : Deep z) (d t : Nat) :
    ∃s : Nat,∀n i : Nat,i≤t → ∀j : Int,atDepth d≤j →
      ray (entry z n) i j=ray (entry seed (s+n)) i j := by
  obtain ⟨s,f⟩ := (criterion h).mp g (d+2*t)
  refine ⟨s,fun n i l j v => ?_⟩
  rw [← sum]
  exact future f n i l j v

theorem copy (f : Local P) (g : ∀d : Nat,∃m : Nat,Prefix (entry y m) x d)
    (p : Occurs x P) : Occurs y P := by
  obtain ⟨n,a⟩ := p
  obtain ⟨d,v⟩ := f _ a
  obtain ⟨m,q⟩ := g d
  exact ⟨m+n,v _ (by rw [← sum];exact carry q n)⟩

theorem language (h : Controller z) (g : Deep z) (f : Local P) :
    Occurs z P ↔ Occurs seed P := by
  have a := (criterion h).mp g
  constructor
  · refine copy f (fun d => ?_)
    obtain ⟨m,q⟩ := a d
    exact ⟨m,fun i l => (q i l).symm⟩
  refine copy f (fun d => ?_)
  obtain ⟨_,q⟩ := a d
  exact reach q

theorem recurrent (h : Controller z) (f : Local P) :
    Occurs z P ↔ Recurs z P := by
  constructor
  · rintro ⟨n,a⟩
    obtain ⟨d,v⟩ := f _ a
    refine ⟨n,d,fun m => v _ ?_⟩
    rw [← sum]
    exact carry (back h m d) n
  rintro ⟨n,d,v⟩
  exact ⟨_,v 0⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Orbit
