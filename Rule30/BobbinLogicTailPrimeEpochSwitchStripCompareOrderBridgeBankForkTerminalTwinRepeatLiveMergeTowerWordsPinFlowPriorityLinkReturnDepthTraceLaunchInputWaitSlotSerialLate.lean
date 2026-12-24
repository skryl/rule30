import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialGaps

/-! Add just one western high to the blank seed. Put it at
any missing depth. The first alarm is exactly launch 2^(k+1)
where k is the first rank above that depth. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial

def pin (d : Nat) := packet d false

def First (z : Row) (n : Nat) := Alarm z n ∧ ∀j : Nat,j<n → ¬Alarm z j

variable {d k : Nat}

theorem one (d : Nat) (i : Int) (q : i≠atDepth d) : pin d i=seed i := by
  rw [pin,packet,if_neg q]
  split
  · rename_i f
    rw [f,seed,west _ _ _ (by unfold atDepth;omega)]
  rfl

theorem phaseZero (l : 0<d) (v : Missing d) (a : Next d k) (n : Nat) :
    Alarm (pin d) n ↔ 2^k<n ∧ n%2^k=0 := by
  have h : Controller (pin d) := controller l false
  have m : Mark (entry (pin d) 0) d := by
    rw [entry,epoch,Nat.mul_zero,Bridge.zero]
    exact mark l false
  obtain ⟨r,_,q⟩ := phase h (ends l false) v a ⟨0,m⟩
  obtain ⟨s,b,g⟩ := together h a ⟨0,m⟩
  have u := (g 0).mp m
  rw [Nat.zero_mod] at u
  have j : 0<2^k := Nat.pow_pos (by decide)
  have w : Mark (entry (pin d) (2^k+2^k)) d := by
    rw [g,Nat.add_mod_right,Nat.mod_self,u]
  have e := ((q _).mp ((exactTime h (ends l false) v a _ w).mpr (by omega))).2
  rw [Nat.add_mod_right,Nat.mod_self] at e
  rw [q,← e]

theorem firstAlarm (l : 0<d) (v : Missing d) (a : Next d k) :
    First (pin d) (2^(k+1)) := by
  have g : 0<2^k := Nat.pow_pos (by decide)
  rw [First,Nat.pow_succ,Nat.mul_two,phaseZero l v a]
  refine ⟨⟨by omega,by rw [Nat.add_mod_right,Nat.mod_self]⟩,?_⟩
  intro n u q
  obtain ⟨b,p⟩ := (phaseZero l v a n).mp q
  have e := Nat.add_mod_right (n-2^k) (2^k)
  rw [Nat.sub_add_cancel (by omega),p,Nat.mod_eq_of_lt (by omega : n-2^k<2^k)] at e
  omega

theorem delay (limit : Nat) :
    ∃d n : Nat,limit<d ∧ limit<n ∧
      (∀i : Int,i≠atDepth d → pin d i=seed i) ∧ pin d (atDepth d)=true ∧
      Controller (pin d) ∧ Ends (pin d) ∧ First (pin d) n := by
  obtain ⟨d,k,b,c,a,v⟩ := unbounded limit
  have l : 0<d := by omega
  have g : k+1<2^(k+1) := Nat.lt_two_pow_self
  exact ⟨d,2^(k+1),b,by omega,one d,(mark l false).one,
    controller l false,ends l false,firstAlarm l v a⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
