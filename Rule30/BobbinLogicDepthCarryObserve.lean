import Rule30.BobbinLogicDepthCarryWindow
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputDynamic

/-! Only the eastern part of the later pair matters for an odd-depth comparison. The observation survives any changes behind the old marker. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

open Depth.Trace Depth.Trace.Launch

def probe (z : Row) (q v : Nat) (j : Int) :=
  Rule30.run z (q+v) (↑q+j-↑v)

def both (z : Row) (q v : Nat) := probe z q v (-26) && probe z q v (-25)

def Scan (z : Row) (s t : Nat) :=
  0<s ∧ Input.clock z s ∧ (∀v : Nat,v<t → both z s v=true) ∧ both z s t=false

def delta (z : Row) (s t : Nat) : Int := if probe z s t (-25) then 2 else 1

def trail (z : Row) (s t r : Nat) : Int :=
  ↑s-24-↑t-delta z s t - 1 + (↑r - ↑(s+t+1 : Nat))

def Arrive (z : Row) (s t r : Nat) :=
  ∃q v : Nat, 0<q ∧ Input.clock z q ∧ r=q+v ∧ s+t<r ∧
    (↑q-26-↑v : Int)=trail z s t r+delta z s t ∧
    (∀i : Nat,i<v → both z q i=true) ∧
    (if probe z s t (-25) then both z q v else probe z q v (-25))=true

def Reported (z : Row) (s t r : Nat) :=
  Arrive z s t r ∧ ∀ i : Nat,i<r → ¬ Arrive z s t i

variable {z : Row} {s t : Nat} (h : Event s t)
  (g : Admits false false (Launch.distance s t) z)

include g

theorem readyPatch : Input.Controller z := by
  intro i
  exact (g _ (by unfold atDepth;omega)).trans (Launch.original i)

theorem lightPatch (q : Nat) : Input.clock z q ↔ Light q := by
  rw [Input.header (readyPatch g),detect,exactly]

theorem tapPatch (q v : Nat) (j : Int)
    (e : atDepth (Launch.distance s t) ≤ j-2*↑v) :
    probe z q v j=Launch.tap q v j := by
  unfold probe Launch.tap
  rw [show ↑q+j-↑v=↑(q+v:Nat)+(j-2*↑v) by omega,← Bridge.site,← Bridge.site]
  exact carried g _ _ (by omega)

include h

theorem equalSide (q : Nat) :
    probe z q t (-25)=Launch.tap q t (-25) := by
  apply tapPatch g
  have f := (Launch.nearest h).1
  unfold atDepth Launch.distance at *
  split <;> omega

theorem equalPair (q v : Nat) (b : v<t ∨ (v=t ∧ Launch.tap s t (-25)=true)) :
    both z q v=Launch.high q v := by
  have e : atDepth (Launch.distance s t) ≤ -26-2*↑v := by
    unfold atDepth Launch.distance
    rcases b with l|⟨rfl,f⟩
    · split <;> omega
    rw [if_pos f];omega
  rw [both,Launch.high,tapPatch g _ _ _ e,tapPatch g _ _ _ (by omega)]

theorem sameLine (r : Nat) :
    trail z s t r=line s t r ∧ delta z s t=shift s t := by
  rw [trail,delta,equalSide h g,shift,line,Launch.target,Launch.pick]
  cases Launch.tap s t (-25) <;> simp <;> omega

theorem sameScan : Scan z s t := by
  refine ⟨h.start,(lightPatch g s).mpr ((detect _).mpr h.header),?_,?_⟩
  · intro v l
    rw [equalPair h g _ _ (Or.inl l),h.before v l]
  cases b : Launch.tap s t (-25) with
  | false => rw [both,equalSide h g,b,Bool.and_false]
  | true => rw [equalPair h g _ _ (Or.inr ⟨rfl,b⟩),h.low]

theorem sameArrival (r : Nat) : Arrive z s t r ↔ Signal s t r := by
  have m (q v : Nat) (a : r=q+v) (b : (↑q-26-↑v : Int)=line s t r+shift s t) :
      v=t := (meet s t q v).mp (by rw [← a];exact b)
  have p (q : Nat) :
      (∀i : Nat,i<t → both z q i=true) ↔ (∀i : Nat,i<t → Launch.high q i=true) :=
    ⟨fun f i a => (equalPair h g q i (Or.inl a)).symm.trans (f i a),
      fun f i a => (equalPair h g q i (Or.inl a)).trans (f i a)⟩
  have u (q : Nat) :
      (if probe z s t (-25) then both z q t else probe z q t (-25))=
      (if Launch.tap s t (-25) then Launch.high q t else Launch.tap q t (-25)) := by
    rw [equalSide h g,equalSide h g]
    split
    · exact equalPair h g _ _ (Or.inr ⟨rfl,by assumption⟩)
    rfl
  rw [Arrive,(sameLine h g r).1,(sameLine h g r).2]
  constructor
  · rintro ⟨q,v,b,c,a,l,e,f,x⟩
    have := m q v a e
    subst v
    exact ⟨q,t,b,(lightPatch g q).mp c,a,l,e,(p q).mp f,(u q).symm.trans x⟩
  rintro ⟨q,v,b,c,a,l,e,f,x⟩
  have := m q v a e
  subst v
  exact ⟨q,t,b,(lightPatch g q).mpr c,a,l,e,(p q).mpr f,(u q).trans x⟩

theorem sameContact (r : Nat) : Reported z s t r ↔ Contact s t r := by
  simp only [Reported,Contact,sameArrival h g]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
