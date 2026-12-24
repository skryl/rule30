import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanDuring

/-! The same signal selects the address and drives a
sequence of controlled writes at the candidate. All four
local operands can vary independently across a fixed family. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span

def Action (z a : Row) (i k n count : Nat) (u x y w : Bool) :=
  let j := stage i k
  let b := receive a j n
  let d := depth z j
  (earlyBit z a i k n ^^ earlySign z i k)=u ∧
  (signal z a i k n ^^ polarity z i k)=u ∧
  Use.Carry.Chain b 0 (21+d) count u x y w ∧
  ∃e : Nat,d≤e ∧ Has b e ∧ First b (lag e) ∧ address b (lag e)=e ∧
    (e=d ↔ u=true)

variable {z a : Row} {i k n count : Nat} {u x y w : Bool} (h : Seed z)
include h

theorem action (f : In z (stage i k) a) (s : Stops a)
    (l : 4*count<depth z (stage i k))
    (q : Data z a (stage i k) n u x y w) : Action z a i k n count u x y w := by
  have b := (transmit h f n).symm.trans (mode q)
  obtain ⟨e,g,r,p,v,c⟩ := chooses h f s n
  refine ⟨(sameData h f n).trans b,b,?_,e,g,r,p,v,?_⟩
  · apply Use.Carry.repeated _ _ q
    intro t m
    rw [Nat.zero_add]
    exact quiet h f n t (by omega)
  rw [←b,show ∀x y : Bool,(x ^^ y)=true ↔ x≠y by decide]
  exact c

theorem all (i k count : Nat) (l : 4*count<depth z (stage i k)) (n : Nat)
    (u x y w : Bool) :
    ∃a : Row,Family z (stage i k) a ∧ Stops a ∧
      ∀m : Nat,Action z a i k (n+16*m) count u x y w := by
  obtain ⟨a,g,q,_⟩ := inputs z (stage i k) n u x y w
  have s := finite h g
  exact ⟨a,g,s,fun m => action h (valid g) s l (returns h (valid g) q m)⟩

theorem arbitrary (i count limit : Nat) :
    ∃k : Nat,
      start z i+limit<block (stage i k) ∧
      depth z i+limit<depth z (stage i k) ∧
      (∀n : Nat,∀u x y w : Bool,∃a : Row,Family z (stage i k) a ∧ Stops a ∧
         ∀m : Nat,Action z a i k (n+16*m) count u x y w) ∧
      (∀n : Nat,Running z z i k n count ∧
        signal z z i k (n+1)=(!signal z z i k n)) := by
  let k := limit+4*count
  have p := lagged h i k
  have q := farther h i k
  have l : 4*count<depth z (stage i k) := by unfold k at *;omega
  have f : In z (stage i k) z := fun _ _ => rfl
  exact ⟨k,by unfold k at *;omega,by unfold k at *;omega,all h i k count l,
    fun n => ⟨execute h f n l,alternate h f n⟩⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
