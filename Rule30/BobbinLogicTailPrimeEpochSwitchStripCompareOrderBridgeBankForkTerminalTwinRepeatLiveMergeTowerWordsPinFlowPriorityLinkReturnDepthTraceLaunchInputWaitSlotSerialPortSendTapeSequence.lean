import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeAction

/-! A single finite initial patch, with blank exteriors,
executes the preloaded sequence on infinitely many returns.
The schedule depends on record lengths alone. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape

def count (rs : List Record) := (rs.map fun r => r.1.length+1).sum

def machine (i : Nat) (v : Bool) (rs : List Record) := row i 0 v false (encode rs)

theorem length (rs : List Record) : (encode rs).length=count rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (block r++encode rs).length=r.1.length+1+count rs
    rw [List.length_append,ih,block,List.length_append,testLength];rfl

theorem ends (i : Nat) (v : Bool) (rs : List Record) : Ends (machine i v rs) :=
  finite _ _ _ _ _

theorem one (i : Nat) (rs : List Record) (j : Int) (l : j≠atDepth (port i)) :
    machine i false rs j=machine i true rs j := pin _ _ _ _ _ l

theorem repeated (i j : Nat) (v : Bool) (rs : List Record) :
    let x := machine i v rs
    let s := launch i 0 (count rs) j
    let t := Marker.cost (count rs) 0
    j<s ∧ Mark (entry x s) (rankDepth i) ∧ choice x i s=v ∧
    Boot x i s 0 (choice x i s) (encode rs) ∧
    Use.cell (state x i s) t (port i+2*t)=process (choice x i s) rs := by
  rw [←length]
  obtain ⟨m,e,h⟩ := here i j v (encode rs)
  refine ⟨later _ _ _ _,m,e,h,?_⟩
  simpa only [machine,target,Nat.mul_zero,Nat.add_zero,Nat.zero_add,compile] using answer h

theorem enabled (i j : Nat) (v : Bool) (u : List Bool) (z : Bool) :
    let x := machine i v [(u,z)]
    let s := launch i 0 (u.length+1) j
    let t := Marker.cost (u.length+1) 0
    let h := port i+2*t
    let out := Use.cell (state x i s) t h
    x (atDepth h)=z ∧ out=(z ^^ (v && zero u)) ∧
    (out≠z ↔ v=true ∧ ∀b∈u,b=false) := by
  let x := machine i v [(u,z)]
  let s := launch i 0 (u.length+1) j
  have a : count [(u,z)]=u.length+1 := by simp [count]
  have r := repeated i j v [(u,z)]
  rw [a] at r
  obtain ⟨_,_,e,g,f⟩ := r
  rw [e] at f
  have h := toggle [] [] u z g
  have d : Marker.cost (u.length+1) 0=Marker.cost u.length 1+Marker.delay (Marker.width 0) := by
    have l := Marker.size u.length 1
    have q := Marker.size (u.length+1) 0
    rw [Nat.add_zero] at q
    rw [show Marker.width 1=2*Marker.delay (Marker.width 0)+Marker.width 0 from rfl] at l
    omega
  refine ⟨?_,f,?_⟩
  · simpa only [target,encode,List.flatMap_nil,List.length_nil,Nat.mul_zero,Nat.add_zero,
      Nat.zero_add,d] using h.2.1
  dsimp only
  rw [f,←exactZero]
  change (z ^^ (v && zero u))≠z ↔ _
  cases z <;> cases v <;> cases zero u <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
