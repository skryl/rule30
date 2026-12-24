import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputDynamic

/-! The exact amount of blank western space tested by a
given wait. Every two additional cells of memory add one
tick to the possible waiting time. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait

def Clear (z : Row) (width : Nat) :=
  ∀d : Nat,0<d → d≤width → z (atDepth d)=false

def Quiet (z : Row) (t : Nat) :=
  ∀i : Nat,i≤t → watch z i=true

def Long (z : Row) (n t : Nat) := Quiet (entry z n) t

variable {z : Row} {t d : Nat}

theorem base (h : Controller z) :
    Clear z d ↔ Match z seed (atDepth (d+1)) := by
  constructor
  · intro g i l
    by_cases v : -27<i
    · exact matchBase h i v
    unfold atDepth at l
    have q := g (-26-i).toNat (by omega) (by omega)
    rw [show atDepth (-26-i).toNat=i by unfold atDepth;omega] at q
    exact q.trans (west false false _ (by omega)).symm
  intro g i l u
  exact (g _ (by unfold atDepth;omega)).trans (west false false _ (by unfold atDepth;omega))

theorem before (h : Controller z) : Quiet z t ↔ Clear z (2*t) := by
  constructor
  · intro g d l u
    cases f : z (atDepth d) with
    | false => rfl
    | true =>
      obtain ⟨i,p,q,m,r⟩ := Depth.first d l f
      have v := (locate h ⟨p,m,r⟩).1.2
      rw [g _ (by unfold lag;omega)] at v
      contradiction
  intro g i l
  have f := (base h).mp g
  rw [watch,Pin.ahead f i _ (by unfold atDepth;omega),
    Pin.ahead f i (-25) (by unfold atDepth;omega),seed,
    (trace false false _).1,(trace false false _).2]
  rfl

theorem long (h : Controller z) (n : Nat) :
    Long z n t ↔ Match (entry z n) seed (atDepth (2*t+1)) :=
  (before (returnAt h n)).trans (base (returnAt h n))

theorem earlier {m : Nat} (f : Seen z m) : Quiet z t ↔ t<m := by
  constructor
  · intro h
    by_cases q : t<m
    · exact q
    have g := h m (by omega)
    rw [f.2] at g
    contradiction
  exact fun g i l => f.1 i (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait
