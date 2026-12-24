import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitShift

/-! The launches with waiting time greater than a threshold
form either the empty set, or a single residue class. The
modulus depends only on the threshold. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait

variable {z : Row} {s t : Nat}

theorem repeatAt (h : Controller z) (s t n : Nat) :
    Long z (s+2^(2*t)*n) t ↔ Long z s t := by
  have f := reset h n (2*t)
  have g := carried f (8192*s)
  have e : Match (entry z (s+2^(2*t)*n)) (entry z s) (atDepth (2*t+1)) := by
    rw [Nat.add_comm,joint,show atDepth (2*t+1)= -27-↑(2*t:Nat) by unfold atDepth;omega]
    exact g
  rw [long h,long h]
  exact ⟨fun v i l => (e i l).symm.trans (v i l),fun v i l => (e i l).trans (v i l)⟩

theorem addMod {p : Nat} (l : 0<p) (s n : Nat) :
    (s+n)%p=s%p ↔ n%p=0 := by
  have h := Nat.mod_add_mod_eq (a:=s) (b:=n) (c:=p)
  have a := Nat.mod_lt s l
  have b := Nat.mod_lt n l
  split at h <;> omega

theorem divides (t : Nat) : ∃d : Nat,2^(2*t)=modulus t*d := by
  have h : count false false t≤2*t := (bounds false false t (2*t)).1
  refine ⟨2^(2*t-count false false t),?_⟩
  rw [modulus,← Nat.pow_add,Nat.add_sub_of_le h]

theorem congruent (h : Controller z) (g : Long z s t) (n : Nat) :
    Long z n t ↔ n%modulus t=s%modulus t := by
  let m := n+2^(2*t)*s
  have a : s≤m := by
    have p : 1≤2^(2*t) := Nat.pow_pos (by decide)
    have q := Nat.mul_le_mul_right s p
    unfold m;omega
  have e : m%modulus t=n%modulus t := by
    obtain ⟨d,p⟩ := divides t
    unfold m
    rw [p,Nat.mul_assoc,Nat.add_comm,Nat.mul_add_mod]
  have q := schedule h g (m-s)
  have f := addMod (show 0<modulus t by unfold modulus;exact Nat.pow_pos (by decide)) s (m-s)
  rw [Nat.add_sub_of_le a] at q f
  rw [← repeatAt h n t s,← e]
  exact q.trans f.symm

theorem casesAt (h : Controller z) (t : Nat) :
    (∀n : Nat,¬Long z n t) ∨
    ∃r : Nat,r<modulus t ∧ ∀n : Nat,Long z n t ↔ n%modulus t=r := by
  by_cases q : ∃n : Nat,Long z n t
  · obtain ⟨n,g⟩ := q
    exact Or.inr ⟨n%modulus t,Nat.mod_lt n (Nat.pow_pos (by decide)),congruent h g⟩
  exact Or.inl (fun n g => q ⟨n,g⟩)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait
