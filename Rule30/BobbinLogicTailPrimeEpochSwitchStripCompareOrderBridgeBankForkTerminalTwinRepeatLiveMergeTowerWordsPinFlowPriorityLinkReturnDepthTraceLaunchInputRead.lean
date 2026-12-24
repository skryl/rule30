import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInput

/-! The first falling pair identifies the nearest occupied
depth of arbitrary current memory. The receiver itself does
not need the depth, the epoch number or an end time. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
open Carrier (ray)

def Seen (z : Row) (t : Nat) :=
  (∀u : Nat,u<t → watch z u=true) ∧ watch z t=false

def address (z : Row) (t : Nat) :=
  2*t-(if ray z t (-25) then 0 else 1)

variable {z : Row} {d t : Nat} (h : Controller z) (r : Mark z d)

theorem unique {u : Nat} (a : Seen z t) (b : Seen z u) : t=u := by
  by_cases l : t<u
  · exact False.elim (Bool.noConfusion (a.2.symm.trans (b.1 t l)))
  by_cases g : u<t
  · exact False.elim (Bool.noConfusion (b.2.symm.trans (a.1 u g)))
  omega

include h r

theorem edgeAt (t : Nat) :
    Use.cell z t d=(!ray seed t (atDepth d+2*↑t)) := by
  have a := r.pos
  have g := edge (prefixAt h r) t
  rw [r.one,show seed (atDepth d)=false from
    west false false _ (by unfold atDepth;omega)] at g
  rw [Use.cell,g,← Use.Range.diagonal]
  simp [Use.cell]

theorem first (l : t<lag d) : watch z t=true := by
  have g := (earlier l).1
  have p := prefixAt h r
  rw [watch,Pin.ahead p t _ g,Pin.ahead p t (-25) (by omega),seed,
    (trace false false t).1,(trace false false t).2]
  rfl

theorem pulse : Use.Range.Pulse z d := by
  refine ⟨r.pos,?_,?_,?_⟩
  · intro u l
    rw [edgeAt h r,seed,Depth.blank _ _ _ _ (earlier l).1];rfl
  · rw [edgeAt h r,aligned,seed,(reference false false d _).1];rfl
  have e := aligned d
  have g := prefixAt h r
  have f := r.pos
  have l : 0<lag d := by unfold lag;omega
  rw [Use.Range.diagonal,Use.Range.near f,Pin.ahead g _ _ (by omega)]
  have v := reference false false d (lag d-1)
  rw [seed,show lag d=lag d-1+1 by omega,Carrier.advance,
    show sensor d+1-2=sensor d-1 by omega,show sensor d+1-1=sensor d by omega,v.1,v.2]
  simp [localRule]

theorem locate : Seen z (lag d) ∧ address z (lag d)=d := by
  have f := (pulse h r).low
  rw [Use.Range.diagonal,aligned] at f
  have e := aligned d
  refine ⟨⟨fun _ l => first h r l,?_⟩,?_⟩
  · rcases near d with q|q <;> rw [q] at f <;> simp [watch,f]
  rcases near d with q|q
  · rw [address,Pin.ahead (prefixAt h r) _ _ (by omega),seed,(trace false false _).2]
    unfold lag
    unfold sensor at q
    simp;omega
  rw [q] at f
  rw [address,f]
  unfold lag
  unfold sensor at q
  simp;omega

omit h r in
theorem launches {n : Nat} (h : Controller z) (l : Ends z) (g : 0<n) :
    ∃t : Nat,Seen (entry z n) t ∧ Mark (entry z n) (address (entry z n) t) := by
  obtain ⟨d,m⟩ := existsMark l g
  obtain ⟨a,b⟩ := locate (returnAt h n) m
  exact ⟨lag d,a,by rw [b];exact m⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
