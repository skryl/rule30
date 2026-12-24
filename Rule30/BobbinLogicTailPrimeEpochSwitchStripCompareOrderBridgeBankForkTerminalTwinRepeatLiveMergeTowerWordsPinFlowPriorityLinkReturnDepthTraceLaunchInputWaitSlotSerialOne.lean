import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialLate

/-! Two inputs differ at one cell. Until a chosen rank all
positive reads use the same addresses and comparisons. The
first opposite comparisons at that rank predict the two
outcomes of the serial alarm. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial

variable {d i n : Nat}

theorem matching (d : Nat) (n : Nat) :
    Match (entry (pin d) n) (entry seed n) (atDepth d) :=
  carried (fun j l => one d j (by omega)) (8192*n)

theorem wire (l : 0<d) (t : Nat) : Use.cell (pin d) t d=(!Use.cell seed t d) := by
  have g : Match (pin d) seed (atDepth d) := fun j e => one _ _ (by omega)
  have a : pin d (atDepth d)=true := (mark l false).one
  have b : seed (atDepth d)=false := west false false _ (by unfold atDepth;omega)
  rw [Use.cell,Use.cell,edge g,a,b]
  simp

theorem earlier (l : 0<n) (u : n<2^i) :
    let x := entry seed n
    let y := entry (pin (rankDepth i+1)) n
    ∃e : Nat,e<rankDepth i ∧ Mark x e ∧ Mark y e ∧ comparison y e=comparison x e := by
  obtain ⟨j,m,r⟩ := factor n l
  have v : j<i := by
    by_cases q : j<i
    · exact q
    have a := Nat.pow_le_pow_right (by decide : 0<2) (show i≤j by omega)
    have b := Nat.mul_le_mul_left (2^j) (show 1≤2*m+1 by omega)
    rw [Nat.mul_one] at b
    omega
  have g : rankDepth j<rankDepth i := increase false false v
  have a : Mark (entry seed n) (rankDepth j) := by rw [r];exact atOdd j m
  refine ⟨_,g,a,Orbit.same a ?_⟩
  intro k q
  exact matching _ _ _ (by unfold atDepth at *;omega)

theorem used (i : Nat) :
    Mark (entry (pin (rankDepth i+1)) (2^i)) (rankDepth i) := by
  have t : Mark (entry seed (2^i)) (rankDepth i) := power _
  have g := matching (rankDepth i+1) (2^i)
  refine ⟨t.pos,(g _ (by unfold atDepth;omega)).trans t.one,?_⟩
  exact fun j l q => (g _ (by unfold atDepth;omega)).trans (t.clear j l q)

theorem opposed (i : Nat) :
    comparison (entry (pin (rankDepth i+1)) (2^i)) (rankDepth i)=
      (!comparison (entry seed (2^i)) (rankDepth i)) := by
  unfold comparison entry epoch Use.cell
  rw [Bridge.add,Bridge.add]
  exact wire (by omega) _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
