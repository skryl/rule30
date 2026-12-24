import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialDetect

/-! The alarm occurs exactly on the second and subsequent
positive visits to an address outside the generated list.
Recognizing the alarm itself needs no access to that list. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial

variable {z : Row} {n d k : Nat}

theorem between (h : Controller z) (m : Mark (entry z n) d) (a : Next d k)
    (b : Top z (n-1) d) : 2^k<n := by
  obtain ⟨s,l,u,v⟩ := b.found
  obtain ⟨j,p⟩ := (successive h v a (n-s)).mp (by rw [Nat.add_sub_of_le (by omega)];exact m)
  have q : 1≤j := by
    by_cases g : j=0
    · subst j;omega
    omega
  have f := Nat.mul_le_mul_left (2^k) q
  rw [Nat.mul_one] at f
  omega

theorem missing (h : Controller z) (f : Ends z) (m : Mark (entry z n) d)
    (b : Top z (n-1) d) : Missing d := by
  intro i e
  subst d
  obtain ⟨s,l,u,v⟩ := b.found
  obtain ⟨j,p⟩ := (successive h v (follows i) (n-s)).mp
    (by rw [Nat.add_sub_of_le (by omega)];exact m)
  have q : 1≤j := by
    by_cases g : j=0
    · subst j;omega
    omega
  have g := Nat.mul_le_mul_left (2^(i+1)) q
  rw [Nat.mul_one,Nat.pow_succ] at g
  have a : 0<2^i := Nat.pow_pos (by decide)
  obtain ⟨_,_,_,e,w,t,_⟩ := selects h f s i v
  change rankDepth i<e at w
  have c : s+2^i≤n-1 := by
    rw [Nat.pow_succ] at p
    omega
  exact Nat.not_lt_of_ge (b.largest _ _ (by omega) c t) w

theorem enough (h : Controller z) (m : Mark (entry z n) d) (a : Next d k)
    (v : Missing d) (l : 2^k<n) : Top z (n-1) d := by
  have g : 0<2^k := Nat.pow_pos (by decide)
  obtain ⟨r,_,u⟩ := together h a ⟨n,m⟩
  have q := (u _).mp m
  have b : (n-2^k)%2^k=r := by
    have p := Nat.add_mod_right (n-2^k) (2^k)
    rw [Nat.sub_add_cancel (by omega)] at p
    exact p.symm.trans q
  exact ⟨⟨n-2^k,by omega,by omega,(u _).mpr b⟩,
    fun i _ _ _ e => atMost h ⟨n,m⟩ v ⟨i,e⟩⟩

theorem signal (h : Controller z) (f : Ends z) (n : Nat) :
    Alarm z n ↔ ∃d k : Nat,Missing d ∧ Next d k ∧ 2^k<n ∧ Mark (entry z n) d := by
  rw [detected h f]
  constructor
  · rintro ⟨d,b,m⟩
    obtain ⟨k,a⟩ := existsNext d
    exact ⟨d,k,missing h f m b,a,between h m a b,m⟩
  rintro ⟨d,k,v,a,l,m⟩
  exact ⟨d,enough h m a v l,m⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
