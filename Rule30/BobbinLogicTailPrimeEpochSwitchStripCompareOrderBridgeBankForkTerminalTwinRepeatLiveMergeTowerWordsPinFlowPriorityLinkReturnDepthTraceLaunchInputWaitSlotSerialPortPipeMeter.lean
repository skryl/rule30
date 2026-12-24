import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeSweep

/-! An enabled modulo-four counter in the first packet.
Each revised value supplies all four inputs to the rest
of that sweep, which may contain arbitrary additional data. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe

def inlet (e : Bool) : Packet := ⟨false,false,false,e⟩

def digit (y z : Bool) : Packet := ⟨false,false,y,z⟩

def count (r : Packet) := (!r.y).toNat+2*r.z.toNat

def Valid (p : Program) := (p 0).u=false ∧ (p 0).x=false

def rounds (e : Bool) (p : Program) : Nat → Program
  | 0 => p
  | n+1 => sweep (inlet e) (rounds e p n)

def rewind (e : Bool) (p : Program) : Nat → Program
  | 0 => p
  | n+1 => rewind e (undo (inlet e) p) n

theorem next (e y z : Bool) :
    write (inlet e) (digit y z)=digit (y ^^ e) (z ^^ (e && !y)) ∧
    count (write (inlet e) (digit y z))=(count (digit y z)+e.toNat)%4 := by
  cases e <;> cases y <;> cases z <;> decide

theorem advances {p : Program} (g : Valid p) (e : Bool) :
    Valid (sweep (inlet e) p) ∧
    count (sweep (inlet e) p 0)=(count (p 0)+e.toNat)%4 := by
  have l : p 0=digit (p 0).y (p 0).z := by
    conv => rhs;rw [digit];arg 1;rw [←g.1]
    rw [←g.2]
  rw [Valid,sweep]
  change ((write (inlet e) (p 0)).u=false ∧ (write (inlet e) (p 0)).x=false) ∧
    count (write (inlet e) (p 0))=_
  rw [l]
  exact ⟨by rw [(next _ _ _).1];exact ⟨rfl,rfl⟩,(next _ _ _).2⟩

theorem value {p : Program} (g : Valid p) (e : Bool) (n : Nat) :
    Valid (rounds e p n) ∧
    count (rounds e p n 0)=(count (p 0)+n*e.toNat)%4 := by
  induction n with
  | zero =>
    refine ⟨g,?_⟩
    rw [rounds,Nat.zero_mul,Nat.add_zero,count]
    cases (p 0).y <;> cases (p 0).z <;> decide
  | succ n ih =>
    have q := advances ih.1 e
    rw [rounds]
    refine ⟨q.1,?_⟩
    rw [q.2,ih.2,Nat.succ_mul]
    omega

theorem restored (p : Program) (e : Bool) (n : Nat) :
    rewind e (rounds e p n) n=p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rounds,rewind,backwards,ih]

theorem execute {a : Row} {t r n : Nat} {e : Bool}
    (h : ∀i : Nat,i<n → state a (t+2*i) r=inlet e) :
    word a (t+2*n) r=rounds e (word a t r) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,whole,h _ (by omega),ih (fun i l => h i (by omega)),rounds]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
