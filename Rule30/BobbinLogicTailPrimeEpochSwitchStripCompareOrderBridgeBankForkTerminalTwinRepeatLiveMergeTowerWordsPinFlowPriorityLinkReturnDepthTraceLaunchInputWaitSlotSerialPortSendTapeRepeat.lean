import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeWrite

/-! A common, data-independent timetable works for all
controls and all lists of the same length. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
open Marker (Op)

def launch (i p n j : Nat) := start i (target i p+(Marker.width n-1)) j

theorem later (i p n j : Nat) : j<launch i p n j := late _ _ _

theorem here (i j : Nat) (v : Bool) (xs : List Op) :
    let x := row i 0 v false xs
    let s := launch i 0 xs.length j
    Mark (entry x s) (rankDepth i) ∧ choice x i s=v ∧
    Boot x i s 0 (choice x i s) xs := by
  have r := recurring (loaded i 0 v (word false xs)) (prefixClear _ _ _ _)
    (target i 0+fuel xs) j
  exact ⟨r.1,direct r⟩

theorem there {p : Nat} (l : 0<p) (i j : Nat) (v b : Bool) (xs : List Op)
    (a : Room p (fuel xs)) :
    let x := row i p v b xs
    let s := launch i p xs.length j
    Mark (entry x s) (rankDepth i) ∧ choice x i s=v ∧
    (∀t : Nat,t<p → Use.cell (state x i s) t (port i+2*t)=v ∧
      Use.cell (state x i s) t (target i p)=b) ∧
    Boot x i s p (b ^^ choice x i s) xs := by
  obtain ⟨f,g,_⟩ := Send.route (i:=i) l a j v (word b xs)
  obtain ⟨r,u⟩ := remote f
  exact ⟨f.sent.source,r,fun t q => ⟨(g t q).1,(g t q).2.trans (lead b xs)⟩,u⟩

theorem distance (i n bound : Nat) :
    ∃p : Nat,bound<p ∧ ∀j : Nat,∀v b : Bool,∀xs : List Op,xs.length=n →
      let x := row i p v b xs
      let s := launch i p n j
      choice x i s=v ∧ Boot x i s p (b ^^ choice x i s) xs := by
  let p := 2^(Marker.width n-1)*(bound+1)
  have u := Orbit.bound (bound+1) (Marker.width n-1)
  have a : bound<p := by unfold p;omega
  refine ⟨p,a,?_⟩
  intro j v b xs e
  subst n
  obtain ⟨_,f,_,g⟩ := there (p:=p) (by omega) i j v b xs (ordinary ⟨_,rfl⟩)
  exact ⟨f,g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
