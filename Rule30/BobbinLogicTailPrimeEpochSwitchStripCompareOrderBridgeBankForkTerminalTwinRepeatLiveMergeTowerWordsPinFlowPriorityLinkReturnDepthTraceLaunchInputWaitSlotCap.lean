import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotReturn

/-! A read outside the generated list is an exact
certificate of a bounded run of this reader. The address
of such a read is the largest address in the whole run. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot

def Visit (z : Row) (d : Nat) := ∃s : Nat,Mark (entry z s) d

variable {z : Row} {d s t : Nat}

theorem capped (h : Controller z) (m : Mark z d) (u : Missing d) (n : Nat) :
    ∃b : Nat,b≤d ∧ Mark (entry z n) b := by
  by_cases l : 0<n
  · obtain ⟨i,j,e⟩ := factor n l
    rw [e]
    by_cases g : rankDepth i<d
    · exact ⟨_,Nat.le_of_lt g,lowAt h m g j⟩
    have a := u i
    exact ⟨d,Nat.le_refl _,returns h m (k:=i) (by omega) _⟩
  rw [show n=0 by omega,entry,epoch,Nat.mul_zero,Bridge.zero]
  exact ⟨d,Nat.le_refl _,m⟩

theorem entire (h : Controller z) (v : Visit z d) (u : Missing d) (n : Nat) :
    ∃b : Nat,b≤d ∧ Mark (entry z n) b := by
  obtain ⟨s,m⟩ := v
  let j := n+2^d*s
  have a : s≤j := by have f := Orbit.bound s d;unfold j;omega
  obtain ⟨b,l,r⟩ := capped (returnAt h s) m u (j-s)
  rw [Orbit.sum,Nat.add_sub_of_le a] at r
  have g := Orbit.multiple h n d s
  refine ⟨b,l,r.pos,(g _ (by unfold atDepth;omega)).symm.trans r.one,?_⟩
  exact fun i q w => (g _ (by unfold atDepth;omega)).symm.trans (r.clear i q w)

theorem blocked (h : Controller z) (v : Visit z d) (u : Missing d) :
    Orbit.Blocked z (lag d) := by
  intro n q
  obtain ⟨b,l,m⟩ := entire h v u n
  have a := ((before (returnAt h n)).mp q) _ m.pos (by unfold lag;omega)
  rw [m.one] at a
  contradiction

theorem maximum (P : Nat → Prop) (b : Nat) (e : ∃n,P n) (f : ∀n,P n → n≤b) :
    ∃n,P n ∧ ∀i,P i → i≤n := by
  induction b with
  | zero =>
    obtain ⟨n,l⟩ := e
    exact ⟨n,l,fun i g => by have a := f i g;omega⟩
  | succ b ih =>
    by_cases u : P (b+1)
    · exact ⟨_,u,f⟩
    refine ih (fun i g => ?_)
    have a := f i g
    have w : i≠b+1 := fun j => u (j ▸ g)
    omega

theorem outside (h : Controller z) (b : Orbit.Blocked z t) :
    ∃d : Nat,Visit z d ∧ Missing d := by
  obtain ⟨n,_,v⟩ := Orbit.bounded h b 0
  obtain ⟨d,⟨s,m⟩,g⟩ := maximum (Visit z) (2*t) ⟨n,0,v⟩
    (fun _ ⟨i,r⟩ => Orbit.short h b i r)
  refine ⟨d,⟨s,m⟩,fun i e => ?_⟩
  subst d
  obtain ⟨u,_,w⟩ := Orbit.bounded h b (s+2^i)
  have a := g u ⟨_,w⟩
  have q := skip (returnAt h s) m 0
  rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one,Orbit.sum] at q
  have f := q _ w.pos a
  rw [w.one] at f
  contradiction

theorem criterion (h : Controller z) :
    Orbit.Deep z ↔ ∀d : Nat,Visit z d → ∃k : Nat,rankDepth k=d := by
  constructor
  · intro p d v
    by_cases f : ∃k : Nat,rankDepth k=d
    · exact f
    have u : Missing d := fun i e => f ⟨i,e⟩
    obtain ⟨n,g⟩ := p (lag d)
    exact False.elim (blocked h v u n g)
  intro p
  rcases Orbit.dichotomy z with f|⟨t,b⟩
  · exact f
  obtain ⟨d,v,u⟩ := outside h b
  obtain ⟨k,l⟩ := p d v
  exact False.elim (u k l)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot
