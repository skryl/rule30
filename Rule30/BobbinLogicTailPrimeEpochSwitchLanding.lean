import Rule30.BobbinLogicTailPrimeEpochSwitchCrossing

/-! At the first crossing of a threshold, choose the furthest new
difference. This guarantees a common continuation at that very tick,
even after arbitrary common loading strictly beyond the crossing. -/

namespace Rule30.WriteChain

set_option maxHeartbeats 4000000

structure Landing (w : Wave) (pin bound : Nat) (events : List Event) (r s : Nat) : Prop where
  range : bound≤r ∧ r≤bound+1
  path : Path w pin events ⟨r,s⟩
  prior : ∀u j, u<s → r≤j → w false u j=w true u j
  beyond : ∀u j, u≤s → r<j → w false u j=w true u j

variable {w v : Wave} {pin bound r s t : Nat} {events : List Event}

theorem landing (h : Follows w) (initial : ∀j, Diff w 0 j → j=pin)
    (safe : ∀t j, Diff w t j → 2≤j)
    (a : Arrives w pin bound events r t) :
    ∃es j, Landing w pin bound es j (t+1) := by
  obtain ⟨lo,hi,past,prior⟩ := a
  have far (u j : Nat) (l : u≤t+1) (q : bound+1<j) : w false u j=w true u j := by
    by_cases e : u≤t
    · exact prior _ _ e (by omega)
    let k := j-2
    rw [show j=k+2 by unfold k;omega,show u=t+1 by omega,h,h,
      prior _ _ (by omega) (by unfold k;omega),prior _ _ (by omega) (by unfold k;omega),
      prior _ _ (by omega) (by unfold k;omega)]
  by_cases diff : Diff w (t+1) (bound+1)
  · obtain ⟨es,e,g,path,alive⟩ := history h initial safe diff
    have et : e.tick=t+1 := by
      have h0 := alive.1
      by_cases h1 : e.tick≤t
      · exact False.elim (alive.2 _ (Nat.le_refl _) h0 (prior _ _ h1 (by omega)))
      omega
    have eq : e=⟨bound+1,t+1⟩ := by cases e;cases g;cases et;rfl
    refine ⟨es,bound+1,⟨by omega,by omega⟩,eq ▸ path,?_,far⟩
    exact fun _ _ hu hj => prior _ _ (by omega) (by omega)
  refine ⟨events,r,⟨lo,hi⟩,past,fun _ _ hu hj => prior _ _ (by omega) (by omega),?_⟩
  intro u j hu hj
  by_cases q : bound+1<j
  · exact far _ _ hu q
  by_cases e : u≤t
  · exact prior _ _ e (by omega)
  rw [show j=bound+1 by omega,show u=t+1 by omega]
  exact Classical.byContradiction diff

private theorem later (h : Follows v) (p : ∀j, r<j → v false s j=v true s j)
    (i j : Nat) (l : r+2*i<j) : v false (s+i) j=v true (s+i) j := by
  induction i generalizing j with
  | zero => exact p _ (by omega)
  | succ i ih =>
    let k := j-2
    rw [show j=k+2 by unfold k;omega,←Nat.add_assoc,h,h,
      ih _ (by unfold k;omega),ih _ (by unfold k;omega),ih _ (by unfold k;omega)]

/-- Loading new data beyond the landing cannot create an earlier
discrepancy there. At r+1 this uses cancellation of the old XOR input. -/
theorem Landing.load (a : Landing w pin bound events r s) (l : 1≤r)
    (h : Follows w) (g : Follows v) (same : Same w v r)
    (common : ∀j, r<j → v false 0 j=v true 0 j) : Landing v pin bound events r s := by
  have before (u j : Nat) (hu : u<s) (hj : r≤j) (eq : r=j) :
      v false u j=v true u j := by
    rw [←same _ _ _ (by omega),←same _ _ _ (by omega)]
    exact a.prior _ _ hu hj
  have kept : ∀u j, u≤s → r<j → v false u j=v true u j := by
    intro u
    induction u with
    | zero => exact fun _ _ hj => common _ hj
    | succ u ih =>
      intro j hu hj
      let k := j-2
      have e : j=k+2 := by unfold k;omega
      by_cases t : k<r
      · have p := a.beyond (u+1) j hu hj
        rw [e,h,h,localRule,localRule,a.beyond u _ (by omega) (by omega)] at p
        have f := Bool.xor_right_inj.mp p
        rw [e,g,g,localRule,localRule,ih _ (by omega) (by omega),
          ←same _ _ (k+1) (by omega),←same _ _ k (by omega),
          ←same true _ (k+1) (by omega),←same true _ k (by omega),f]
      have q (m : Nat) (hm : r≤m) : v false u m=v true u m := by
        by_cases b : r=m
        · exact before u _ (by omega) hm b
        exact ih _ (by omega) (by omega)
      rw [e,g,g,q _ (by omega),q _ (by omega),q _ (by omega)]
  refine ⟨a.range,a.path.transfer same,?_,kept⟩
  · intro u j hu hj
    by_cases q : r=j
    · exact before u j hu hj q
    exact kept _ _ (by omega) (by omega)

theorem Landing.fresh (a : Landing w pin bound events r s) (h : Follows w)
    (i j : Nat) (l : r+2*i<j) : w false (s+i) j=w true (s+i) j :=
  later h (fun _ hj => a.beyond s _ (Nat.le_refl _) hj) i j l

end Rule30.WriteChain
