import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthRepeat

/-! Physical coordinates for repeated reads of generated records.
No deadline is set for the number of reads or their depth. The
epoch and the receiver position are specified by the observer. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
open Carrier (ray)

def observe (x : Row) (p n t : Nat) (i : Int) :=
  Rule30.run x (p*n+t) (↑(p*n:Nat)+i-↑t)

def monitor (x : Row) (p n t : Nat) :=
  observe x p n t (-26) && observe x p n t (-25)

theorem site (x : Row) (p n t : Nat) (i : Int) :
    observe x p n t i=ray (epoch x p n) t i := by
  rw [epoch,restart,ray,observe,show ↑(p*n:Nat)+i-↑t=
    2*↑(p*n:Nat)+i-↑(p*n+t:Nat) by omega]

theorem monitorAt (x : Row) (p n t : Nat) :
    monitor x p n t=watch (epoch x p n) t := by rw [monitor,watch,site,site]

theorem result (a b : Bool) (k : Nat) :
    let x := program a b
    let p := period k
    ∃d : Nat,k<d ∧ d≤2*p ∧ Record x p d ∧
      ∀n : Nat,
        let t := lag d
        let j := sensor d
        let q := answer x p d (2*n+1)
        (∀u : Nat,u<t → monitor x p n u=true) ∧
        monitor x p (4*n) t=true ∧ monitor x p (2*n+1) t=false ∧
        observe x p (2*n) t j=true ∧ observe x p (2*n+1) t j=false ∧
        observe x p (2*n+1) t (j-1)=q ∧
        observe x p (2*n+1) (t+1) (j+1)=(value d == q) := by
  obtain ⟨d,l,h,r⟩ := existsRecord a b k
  refine ⟨d,l,h,r,?_⟩
  intro n
  dsimp only
  simp only [monitorAt,site]
  exact ⟨fun _ u => prior r _ u,idle r n,alert r n,hold r n,drop r n,
    arrived r n,compare r n⟩

theorem unbounded (a b : Bool) (limit : Nat) :
    let x := program a b
    ∃p t : Nat,0<p ∧ limit<t ∧ t≤p ∧
      ∀n : Nat,
        (∀u : Nat,u<t → monitor x p n u=true) ∧
        monitor x p (4*n) t=true ∧ monitor x p (2*n+1) t=false := by
  obtain ⟨d,l,h,_,r⟩ := result a b (2*limit)
  refine ⟨period (2*limit),lag d,positive _,by unfold lag;omega,by unfold lag;omega,?_⟩
  intro n
  have u := r n
  exact ⟨u.1,u.2.1,u.2.2.1⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
