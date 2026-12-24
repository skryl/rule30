import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortAction

/-! Four independent initial cells can vary without changing
the already established record or the control at contact. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port

def Stops (x : Row) (d : Nat) := ∀j : Int,j<atDepth d → x j=false

variable {x y : Row} {d e n : Nat}

theorem finite (h : Controller x) (q : Stops x d) : Ends x := by
  have f : ∃i : Nat,x (atDepth i)=true := ⟨0,Return.data h⟩
  have g : ∀i : Nat,x (atDepth i)=true → i≤d := by
    intro i m
    by_cases l : i≤d
    · exact l
    rw [q _ (by unfold atDepth;omega)] at m
    contradiction
  obtain ⟨i,v,a⟩ := maximum _ d f g
  refine ⟨atDepth i,by unfold atDepth;omega,v,?_⟩
  intro j p
  cases r : x j with
  | false => rfl
  | true =>
    have l := a (-26-j).toNat (by
      rw [show atDepth (-26-j).toNat=j by unfold atDepth at *;omega];exact r)
    unfold atDepth at p
    omega

variable (g : Use.Range.RangeOf x y d 4)
include g

theorem valid (h : Controller x) : Controller y := by
  intro i
  exact (g _ (Or.inr (by unfold atDepth;omega))).trans (h i)

theorem exterior (f : Stops x d) : Stops y (d+4) :=
  fun i l => (g _ (Or.inl l)).trans (f _ (by unfold atDepth at *;omega))

theorem unchanged (n : Nat) : Orbit.Prefix (entry y n) (entry x n) d :=
  Orbit.carry (fun _ r => g _ (Or.inr (by unfold atDepth at *;omega))) _

theorem sameMark (a : Mark (entry x n) e) (l : e≤d) : Mark (entry y n) e := by
  have p := unchanged g n
  refine ⟨a.pos,(p _ (by unfold atDepth;omega)).trans a.one,?_⟩
  exact fun i u v => (p _ (by unfold atDepth;omega)).trans (a.clear i u v)

theorem sameTop (f : Ends x) (b : Top x n d) : Top y n d := by
  obtain ⟨s,l,u,m⟩ := b.found
  refine ⟨⟨s,l,u,sameMark g m (Nat.le_refl _)⟩,?_⟩
  intro j i a q w
  obtain ⟨r,v⟩ := existsMark f a
  have c := b.largest j r a q v
  exact (distinct w (sameMark g v c)).symm ▸ c

theorem sameControl (h : Controller x) (f : Stops x d) (l : 0<n)
    (a : Mark (entry x n) e) (p : d≤e) :
    Controller y ∧ Ends y ∧ ∃j : Nat,Mark (entry y n) j ∧ d≤j ∧ (d<j ↔ d<e) := by
  have c := valid g h
  have b := finite c (exterior g f)
  obtain ⟨j,v⟩ := existsMark b l
  refine ⟨c,b,j,v,?_⟩
  by_cases q : d=e
  · have u := distinct v (sameMark g a (by omega))
    omega
  have r : d<j := by
    by_cases u : d<j
    · exact u
    have r := (unchanged g n _ (by unfold atDepth;omega : atDepth (d+1)<atDepth j)).trans
      (a.clear j v.pos (by omega))
    rw [v.one] at r
    contradiction
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
