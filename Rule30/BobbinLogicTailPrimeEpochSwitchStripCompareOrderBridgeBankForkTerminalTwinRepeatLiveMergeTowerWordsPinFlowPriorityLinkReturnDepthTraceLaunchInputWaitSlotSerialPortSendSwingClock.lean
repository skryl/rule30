import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingPulse

/-! A fixed 46-cell word on the east-moving edge recognizes
the 362-tick phase of exactly the even epochs at all times. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing

def instant (m : Nat) := 16384*m+362

def Tick (z : Row) (t : Nat) :=
  ∀i : Nat,i<46 → Bridge.east z t (-33+↑i)=Bridge.east seed 362 (-33+↑i)

variable {z : Row} {x : Bool} {t : Nat}

theorem familiar (m : Nat) :
    Match (Bridge.east seed (16384*m)) seed (atDepth 8) := by
  have b : Mark (entry seed (2^1)) 8 := by rw [←Slot.eight];exact power 1
  have e := prefixAt (returnAt Launch.original _) b
  exact scale (x:=seed) (p:=16384) e m

theorem marker (t : Nat) (h : Match (Bridge.east seed t) seed (atDepth 8)) :
    ∃m : Nat,t=16384*m := by
  have c := (Launch.header t).mpr (fun i l => h i (by unfold atDepth;omega))
  obtain ⟨n,q⟩ := (Launch.exactly _).mp c
  by_cases a : n%2=0
  · exact ⟨n/2,by omega⟩
  have k : Mark (Bridge.east seed t) 7 := by
    have e : Mark (entry seed (2^0*(2*(n/2)+1))) (rankDepth 0) := atOdd 0 (n/2)
    rw [seven,entry,epoch] at e
    rw [q,show n=2^0*(2*(n/2)+1) by omega];exact e
  have v := h (atDepth 7) (by unfold atDepth;omega)
  rw [k.one,seed,Depth.west _ _ _ (by unfold atDepth;omega)] at v
  contradiction

theorem identified (h : Loaded z x) :
    Tick z t ↔ ∃m : Nat,t=instant m := by
  have a : Match z seed (atDepth 8) := (Wait.base (clock h)).mp (blank h)
  constructor
  · intro e
    have b : Match (Bridge.east seed t) (Bridge.east seed 362) (atDepth 8) := by
      intro i l
      by_cases d : 12<i
      · rw [Bridge.site,Bridge.site,(Launch.right t).2 _ (by omega),
          (Launch.right 362).2 _ (by omega)]
      have g := e (i+33).toNat (by unfold atDepth at l;omega)
      rw [show -33+↑(i+33).toNat=i by unfold atDepth at l;omega] at g
      exact (carried a t i l).symm.trans g
    have r := carried b 16022
    rw [Bridge.add,Bridge.add] at r
    obtain ⟨m,q⟩ := marker (t+16022)
      (fun i l => (r i l).trans (familiar 1 i l))
    exact ⟨m-1,by unfold instant;omega⟩
  rintro ⟨m,rfl⟩ i l
  have g : atDepth 8< -33+↑i := by unfold atDepth;omega
  rw [instant,←Bridge.add]
  exact carried (fun j q => (carried a (16384*m) j q).trans (familiar m j q)) 362 _ g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
