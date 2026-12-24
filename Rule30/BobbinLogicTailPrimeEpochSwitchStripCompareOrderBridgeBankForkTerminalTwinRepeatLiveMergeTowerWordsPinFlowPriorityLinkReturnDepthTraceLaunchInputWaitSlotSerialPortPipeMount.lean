import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeScan

/-! A fixed-width layout on a zero background, with one
literal initial control followed by four cells per packet.
Changing the control leaves all program cells unchanged. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
open Use (cell)

def mount (a : Row) (d : Nat) (v : Stream) : Row :=
  fun j => if j<atDepth d then v (atDepth d-1-j).toNat else a j

def load (c : Bool) (p : Program) (n : Nat) :=
  mount (fun j => if j=atDepth 0 then c else false) 0 (finite p n)

theorem mounted (a : Row) (d : Nat) (v : Stream) :
    tape (mount a d v) 0 d=v := by
  funext i
  rw [tape,cell,Bridge.zero,mount,if_pos (by unfold atDepth;omega),
    show (atDepth d-1-atDepth (d+i+1)).toNat=i by unfold atDepth;omega]

theorem holds (a : Row) (d : Nat) (p : Program) (m : Nat) :
    Stores (mount a d (finite p m)) 0 d p m := by
  intro i l
  rw [mounted,finiteCorrect _ _ _ l]

theorem raw (c : Bool) (p : Program) (m : Nat) :
    load c p m (atDepth 0)=c := by
  rw [load,mount,if_neg (by omega),if_pos rfl]

theorem change (c b : Bool) (p : Program) (m : Nat) (j : Int) (l : j≠atDepth 0) :
    load c p m j=load b p m j := by
  simp [load,mount,l]

theorem bounded (c : Bool) (p : Program) (m : Nat) (j : Int)
    (l : j<atDepth (4*m) ∨ atDepth 0<j) : load c p m j=false := by
  rw [load,mount]
  split
  · rw [finite,if_neg (by unfold atDepth at *;omega)]
  rw [if_neg (by unfold atDepth at *;omega)]

theorem scan (c : Bool) (p : Program) (m n : Nat) (l : n≤m) :
    carry (load c p m) 0 0 n=run c p n ∧
      Same (memory (load c p m) 0 0 n) (finite (fun j => p (n+j)) (m-n)) (4*(m-n)) := by
  have a : Ready (load c p m) 0 0 p m n := restAt (holds _ _ _ _) l
  rw [Ready,cell,Bridge.zero,raw] at a
  exact a

theorem transport (c : Bool) (p : Program) (m n : Nat) (l : n<m) :
    carry (load c p m) 0 0 (n+1)=apply (carry (load c p m) 0 0 n) (p n) ∧
      head (memory (load c p m) 0 0 n) 0=p n :=
  ⟨(writes (holds _ _ _ _) l).1,read (holds _ _ _ _) l⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
