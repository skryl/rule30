import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchConcurrent

/-! The same finite launch pattern works with arbitrary
western memory. A finite western extension guarantees a
marker is available at every positive launch. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
open Carrier (ray)

def Controller (z : Row) := Ready z false false true

def entry (z : Row) (n : Nat) := epoch z 8192 n

def clock (z : Row) (t : Nat) :=
  ∀i : Nat,i<13 → Rule30.run z t (↑t-26+↑i)=seed (-26+↑i)

def Ends (z : Row) := ∃j : Int,j≤ -26 ∧ z j=true ∧ ∀i : Int,i<j → z i=false

structure Mark (z : Row) (d : Nat) : Prop where
  pos : 0<d
  one : z (atDepth d)=true
  clear : ∀i : Nat,0<i → i<d → z (atDepth i)=false

variable {z : Row} {d : Nat}

theorem matchBase (h : Controller z) : Match z seed (-27) := by
  intro i l
  have g := (h (i+26).toNat).trans (Launch.original (i+26).toNat).symm
  rwa [show -26+↑(i+26).toNat=i by omega] at g

theorem returnAt (h : Controller z) (n : Nat) : Controller (entry z n) := by
  intro i
  exact (scale (initial h) n _ (by omega)).trans (h i)

theorem header (h : Controller z) (t : Nat) : clock z t ↔ ∃n : Nat,t=8192*n := by
  have e (i : Nat) :
      Rule30.run z t (↑t-26+↑i)=Rule30.run seed t (↑t-26+↑i) := by
    rw [show ↑t-26+↑i=↑t+(-26+↑i) by omega,← Bridge.site,← Bridge.site]
    exact carried (matchBase h) _ _ (by omega)
  rw [← exactly,← detect]
  simp only [clock,Light,e]

theorem boundary {j : Int} (h : z j=true) (g : ∀i : Int,i<j → z i=false) (t : Nat) :
    ray z t j=true ∧ ∀i : Int,i<j → ray z t i=false := by
  induction t with
  | zero => simpa [ray,Rule30.run] using And.intro h g
  | succ t ih =>
    obtain ⟨a,b⟩ := ih
    constructor
    · rw [Carrier.advance,b _ (by omega),b _ (by omega),a];rfl
    intro i l
    rw [Carrier.advance,b _ (by omega),b _ (by omega),b _ l];rfl

theorem existsMark (g : Ends z) {n : Nat} (l : 0<n) : ∃d : Nat,Mark (entry z n) d := by
  obtain ⟨j,r,m,a⟩ := g
  let u := (-26-j+2*↑(8192*n:Nat)).toNat
  have f : entry z n (atDepth u)=true := by
    rw [entry,epoch,Bridge.east,Order.shift,show 2*↑(8192*n:Nat)+atDepth u=j by
      unfold atDepth u;omega]
    exact (boundary m a _).1
  obtain ⟨d,p,_,e,h⟩ := Depth.first u (by unfold u;omega) f
  exact ⟨d,p,e,h⟩

theorem prefixAt (h : Controller z) (r : Mark z d) : Match z seed (atDepth d) := by
  intro i l
  by_cases g : -27<i
  · exact matchBase h i g
  unfold atDepth at l
  have e := r.clear (-26-i).toNat (by omega) (by omega)
  rw [show atDepth (-26-i).toNat=i by unfold atDepth;omega] at e
  exact e.trans (west false false _ (by omega)).symm

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
