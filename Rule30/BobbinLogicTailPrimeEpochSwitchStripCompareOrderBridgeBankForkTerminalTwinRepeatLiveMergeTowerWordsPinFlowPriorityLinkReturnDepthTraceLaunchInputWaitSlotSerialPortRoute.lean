import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortContact

/-! The tracked site is precisely the ray of a comparison
computed at an earlier read. Its neighboring control cell
is low exactly at an alarm contact. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port

def bit (x : Row) (t : Nat) (r : Int) := Bridge.east x t r

def line (z : Row) (q : Nat) (r : Int) := Rule30.run z q (↑q+r-1)

theorem current (z : Row) (n t : Nat) (r : Int) :
    wire (entry z n) t r=line z (8192*n+t) r := by
  rw [wire,entry,epoch,Bridge.add,Bridge.site,line]
  congr 1;omega

theorem former (z : Row) (s d : Nat) :
    line z (8192*s+(lag d+1)) (atDepth d)=comparison (entry z s) d := by
  rw [← current,wire,comparison,Use.cell,show atDepth d-1=atDepth (d+1) by unfold atDepth;omega]

variable {z : Row} {n t : Nat} {r : Int} (h : Controller z) (f : Ends z)
include h f

theorem route (p : Contact z n t r) :
    ∃s d : Nat,0<s ∧ s<n ∧ Mark (entry z s) d ∧ r=atDepth d ∧ t=lag d ∧
      8192*s+lag d+1<8192*n ∧
      line z (8192*s+(lag d+1)) r=comparison (entry z s) d := by
  obtain ⟨d,e,b,m,g,rfl,rfl⟩ := (contact h f).mp p
  obtain ⟨s,l,u,v⟩ := b.found
  have a := available h f b m g l (by omega)
  have q := (free (locate (returnAt h s) v).1).mp a
  exact ⟨s,d,l,by omega,v,rfl,rfl,by omega,former _ _ _⟩

theorem sense (p : Contact z n t r) :
    (bit (entry z n) t r=false ↔ Alarm z n) ∧
    1≤ready (entry z n) t r ∧ ready (entry z n) t r≤3 ∧
    output (entry z n) t r=(wire (entry z n) t r ^^ bit (entry z n) t r) := by
  obtain ⟨d,e,b,m,g,rfl,rfl⟩ := (contact h f).mp p
  obtain ⟨_,_,_,u⟩ := b.found
  refine ⟨?_,clocked (opens (returnAt h n) m u.pos g)⟩
  rw [bit,value (returnAt h n) m g,detected h f]
  constructor
  · intro a
    have q : d=e := by simp at a;omega
    subst e
    exact ⟨d,b,m⟩
  rintro ⟨j,v,w⟩
  have a := Serial.unique b v
  have l := distinct m w
  exact decide_eq_false (by omega)

theorem ceiling : (∃n : Nat,Held z n) ↔ ∃t : Nat,Orbit.Blocked z t := by
  simp only [alarm h f]
  exact complete h f

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
