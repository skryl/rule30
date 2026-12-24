import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotNine

/-! Ignore any launches that overlap the currently active
read or its first write. All of them would read strictly
shallower locations. No count of pending reads is needed. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial

def Free (z : Row) (s n : Nat) :=
  ∃t : Nat,Seen (entry z s) t ∧ 8192*s+t+2≤8192*n

def Resume (z : Row) (s n : Nat) :=
  s<n ∧ Free z s n ∧ ∀i : Nat,s<i → i<n → ¬Free z s i

variable {z : Row} {s n d t : Nat}

theorem free (g : Seen (entry z s) t) :
    Free z s n ↔ 8192*s+t+2≤8192*n := by
  constructor
  · rintro ⟨u,f,p⟩
    rwa [Input.unique g f]
  exact fun a => ⟨t,g,a⟩

theorem skipped (h : Controller z) (m : Mark (entry z s) d) (l : s<n)
    (busy : ¬Free z s n) :
    ∃e : Nat,e<d ∧ Mark (entry z n) e := by
  obtain ⟨i,j,r⟩ := factor (n-s) (by omega)
  have v : n=s+2^i*(2*j+1) := by omega
  have q : rankDepth i<d := by
    by_cases u : rankDepth i<d
    · exact u
    have a : lag (rankDepth i)+2≤8192*2^i := early i
    have b := Nat.mul_le_mul_left (2^i) (show 1≤2*j+1 by omega)
    rw [Nat.mul_one] at b
    exact False.elim (busy ⟨_,(locate (returnAt h s) m).1,by unfold lag at *;omega⟩)
  rw [v,← Orbit.sum]
  exact ⟨_,q,lowAt (returnAt h s) m q j⟩

theorem resume (g : Seen (entry z s) t) (l : s<n)
    (b : ¬Free z s (n-1)) (a : Free z s n) : Resume z s n := by
  refine ⟨l,a,fun i _ p v => b ?_⟩
  rw [free g] at v ⊢
  omega

theorem schedule (h : Controller z) (g : Seen (entry z s) t) :
    Resume z s n ↔ Input.clock z (8192*n) ∧ 8192*s+t+2≤8192*n ∧
      ∀q : Nat,8192*s+t+2≤q → q<8192*n → ¬Input.clock z q := by
  constructor
  · rintro ⟨l,a,b⟩
    refine ⟨(Input.header h _).mpr ⟨_,rfl⟩,(free g).mp a,?_⟩
    intro q u v f
    obtain ⟨i,rfl⟩ := (Input.header h _).mp f
    exact b i (by omega) (by omega) ((free g).mpr u)
  rintro ⟨_,u,f⟩
  exact ⟨by omega,(free g).mpr u,fun i _ p a =>
    f _ ((free g).mp a) (by omega) ((Input.header h _).mpr ⟨_,rfl⟩)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
