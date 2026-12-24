import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotCap

/-! A bounded reader visits all generated depths up to
its cap and one exceptional address. An unbounded reader
visits exactly the generated depths. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot

variable {z : Row} {d e k : Nat}

theorem finite (d : Nat) : Missing d ↔ ∀i : Nat,i<d → rankDepth i≠d := by
  refine ⟨fun u i _ => u i,?_⟩
  intro f i a
  have g : i<rankDepth i := (rank false false i).1
  exact f i (by omega) a

theorem allLower (h : Controller z) (v : Visit z d) (l : rankDepth k<d) :
    Visit z (rankDepth k) := by
  obtain ⟨s,m⟩ := v
  have q := lowAt (returnAt h s) m l 0
  rw [Orbit.sum] at q
  exact ⟨_,q⟩

theorem atMost (h : Controller z) (v : Visit z d) (u : Missing d)
    (w : Visit z e) : e≤d := by
  obtain ⟨n,f⟩ := w
  obtain ⟨b,l,g⟩ := entire h v u n
  exact (distinct f g).symm ▸ l

theorem listBounded (h : Controller z) (v : Visit z d) (u : Missing d) (e : Nat) :
    Visit z e ↔ e=d ∨ (e<d ∧ ∃k : Nat,rankDepth k=e) := by
  constructor
  · intro w
    by_cases l : e=d
    · exact Or.inl l
    have a := atMost h v u w
    refine Or.inr ⟨by omega,?_⟩
    by_cases q : ∃k : Nat,rankDepth k=e
    · exact q
    have p := atMost h w (fun k g => q ⟨k,g⟩) v
    omega
  rintro (rfl|⟨a,k,rfl⟩)
  · exact v
  exact allLower h v a

theorem listDeep (h : Controller z) (g : Orbit.Deep z) (e : Nat) :
    Visit z e ↔ ∃k : Nat,rankDepth k=e := by
  refine ⟨(criterion h).mp g e,?_⟩
  rintro ⟨k,rfl⟩
  obtain ⟨s,f⟩ := g (rankDepth k)
  have w := after h f (2^k)
  have a : Mark (entry seed (2^k)) (rankDepth k) := power k
  refine ⟨_,a.pos,(w _ (by unfold atDepth;omega)).trans a.one,?_⟩
  exact fun i l u => (w _ (by unfold atDepth;omega)).trans (a.clear i l u)

theorem small (a : Next d k) : k≤d := by
  by_cases l : d<k
  · have q := a.prior d l
    have p : d<rankDepth d := (rank false false d).1
    omega
  omega

theorem together (h : Controller z) (a : Next d k) (v : Visit z d) :
    ∃r : Nat,r<2^k ∧ ∀n : Nat,Mark (entry z n) d ↔ n%2^k=r := by
  obtain ⟨s,m⟩ := v
  have p : 0<2^k := Nat.pow_pos (by decide)
  refine ⟨s%2^k,Nat.mod_lt _ p,fun n => ?_⟩
  let j := n+2^d*s
  have l : s≤j := by have f := Orbit.bound s d;unfold j;omega
  have e : j%2^k=n%2^k := by
    have q : 2^d=2^k*2^(d-k) := by rw [← Nat.pow_add,Nat.add_sub_of_le (small a)]
    unfold j
    rw [q,Nat.mul_assoc,Nat.add_comm,Nat.mul_add_mod]
  have b := successive h m a (j-s)
  have f := addMod p s (j-s)
  rw [Nat.add_sub_of_le l] at b f
  rw [e] at f
  have q : Mark (entry z j) d ↔ n%2^k=s%2^k := by
    rw [b,f,← Nat.dvd_iff_mod_eq_zero]
    rfl
  have g := Orbit.multiple h n d s
  rw [← q]
  constructor
  · intro r
    refine ⟨r.pos,(g _ (by unfold atDepth;omega)).trans r.one,?_⟩
    exact fun i u w => (g _ (by unfold atDepth;omega)).trans (r.clear i u w)
  intro r
  refine ⟨r.pos,(g _ (by unfold atDepth;omega)).symm.trans r.one,?_⟩
  exact fun i u w => (g _ (by unfold atDepth;omega)).symm.trans (r.clear i u w)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot
