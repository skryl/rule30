import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialRecord

/-! The state between any two positive clock pulses comes
from exactly one active or most recently completed scan.
The proof needs no a priori bound on its duration. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial

variable {z : Row} {s n : Nat} {r : Int}

theorem selfBusy (z : Row) (s : Nat) : ¬Free z s s := by
  rintro ⟨_,_,a⟩
  omega

theorem prior (a : Resume z s n) : ¬Free z s (n-1) := by
  by_cases q : n-1=s
  · rw [q];exact selfBusy z s
  have g := a.1
  exact a.2.2 _ (by omega) (by omega)

theorem top (h : Controller z) (f : Ends z) (p : Track z n r) :
    ∃d : Nat,r=atDepth d ∧ Top z n d := by
  induction p with
  | @start t g =>
    obtain ⟨l,m⟩ := marked h f (by decide) g
    refine ⟨address (entry z 1) t,?_,⟨1,by decide,by decide,m⟩,?_⟩
    · rw [physical l rfl,east];omega
    intro i e a b v
    rw [show i=1 by omega] at v
    exact Nat.le_of_eq (distinct v m)
  | @next i j t x u a g ih =>
    obtain ⟨d,rfl,b⟩ := ih
    have q := a.1
    obtain ⟨l,m⟩ := marked h f (by omega) g
    exact ⟨_,record d l rfl,combine (extend h f b (by omega) (prior a)) (by omega) m⟩

theorem cover (h : Controller z) (f : Ends z) (n : Nat) (l : 0<n) :
    ∃s r,0<s ∧ s≤n ∧ Track z s r ∧ ¬Free z s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨t,g,_⟩ := launches h f l
    by_cases q : n=0
    · subst n
      exact ⟨1,_,by decide,by decide,Track.start g,selfBusy z _⟩
    obtain ⟨i,r,u,v,p,b⟩ := ih (by omega)
    by_cases a : Free z i (n+1)
    · obtain ⟨j,w,_⟩ := launches h f u
      exact ⟨_,_,l,Nat.le_refl _,Track.next p (resume w (by omega) b a) g,selfBusy z _⟩
    exact ⟨i,r,u,by omega,p,a⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
