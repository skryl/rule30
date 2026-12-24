import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbitWitness

/-! A test on an unbounded address and the physical
comparison at that read is a read test with one cell of
lookahead. Either comparison level alone occurs on the
blank seed, and recurs for all inputs with unbounded waits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Orbit

def Gate (f : Nat → Bool → Prop) (x : Row) :=
  ∃d : Nat,Mark x d ∧ f d (comparison x d)

def Level (u : Bool) := Gate (fun _ c => c=u)

variable {x y z : Row} {d : Nat}

theorem same (m : Mark x d) (a : Prefix y x (d+1)) :
    Mark y d ∧ comparison y d=comparison x d := by
  refine ⟨⟨m.pos,(a _ (by unfold atDepth;omega)).trans m.one,?_⟩,?_⟩
  · intro i l u
    exact (a _ (by unfold atDepth;omega)).trans (m.clear i l u)
  exact carried a (lag d+1) _ (by unfold atDepth;omega)

theorem test (f : Nat → Bool → Prop) : ReadTest (Gate f) 1 := by
  rintro x ⟨d,m,g⟩
  refine ⟨d,m,fun y l => ⟨d,(same m l).1,?_⟩⟩
  rwa [(same m l).2]

theorem source (u : Bool) : Occurs seed (Level u) := by
  have g (n : Nat) : comparison (entry seed (2*n+1)) 7=flip false (n+1) :=
    (generated n).2.1.trans (Use.gate Use.original n).2.2.2.2
  cases u with
  | false => exact ⟨_,7,(generated 1).1,(g 1).trans (by decide)⟩
  | true => exact ⟨_,7,(generated 0).1,(g 0).trans (by decide)⟩

theorem levels (h : Controller z) (g : Deep z) (u : Bool) : Recurs z (Level u) := by
  have f : Local (Level u) := localTest (test _)
  exact (recurrent h f).mp ((language h g f).mpr (source u))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Orbit
