import Rule30.DoubleRelayKillPinRead

/-! Recover every source head, including the empty state. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
set_option Elab.async false

theorem heads {f : Renew.Route} {z y : Bits} {k : Nat}
    (s : Supply) (e : Renew.spin f z k=some y) (p : Nat) (l : p<phases s.later) :
    (Renew.queue (old s k) s.later f y p).head?=some (head s (input s f z) k p) := by
  by_cases g : p<s.later.length+8
  · rw [Renew.before _ _ _ _ _ (by omega)]
    by_cases h : p<4
    · rw [young _ _ _ _ (by omega),(Fresh.front _ _ _ h).2]
      obtain ⟨a,b,_,c,d,_⟩ := front s e
      have v : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
      rcases v with rfl|rfl|rfl|rfl
      · rw [head,if_pos rfl,firstPin a];simp [invert]
      · rw [head,if_neg (by decide),if_pos (by decide),show 1+1/2=(1:Nat) by rfl,
          firstPin b];simp [invert]
      · rw [head,if_neg (by decide),if_pos (by decide)]
        exact congrArg some (firstPin c).symm
      rw [head,if_neg (by decide),if_pos (by decide),show 3+3/2=(4:Nat) by rfl,
        firstPin d];simp [invert,swap]
    rw [head,if_neg (by omega),if_neg h]
    by_cases a : p<s.later.length+4
    · let j := p-4
      have b : j<s.later.length := by unfold j;omega
      have u : j<(old s k).length := by rwa [old_length]
      rw [if_pos a,(crossed _ e j b).2.2.2.2,show p=j+4 by unfold j;omega,
        delayed _ _ _ _ (by omega),bit,List.getElem?_eq_getElem u,List.drop_eq_getElem_cons u]
      rfl
    rw [if_neg a]
    by_cases b : p=s.later.length+4
    · rw [if_pos b,b,delayed _ _ _ _ (by omega),
        List.drop_eq_nil_of_le (by rw [old_length];omega),Fresh.held,
        active e _ (by unfold turns;omega)]
      rfl
    rw [if_neg b]
    by_cases c : p<s.later.length+7
    · rw [if_pos c]
      obtain ⟨u,v⟩ := used s e
      have w : p=s.later.length+5 ∨ p=s.later.length+6 := by omega
      rcases w with rfl | rfl
      · rw [show s.later.length+5-(s.later.length+5)=0 by omega,firstPin u]
        exact congrArg List.head? (entrance (old s k) s.later y 0 (by decide)).1
      rw [show s.later.length+6-(s.later.length+5)=1 by omega,firstPin v]
      exact congrArg List.head? (entrance (old s k) s.later y 1 (by decide)).1
    rw [if_neg c,if_pos (by omega),reuse,active e _ (by unfold turns resume;omega),
      show p=s.later.length+7 by omega]
    exact congrArg List.head? (entrance (old s k) s.later y 2 (by decide)).1
  let i := p-(s.later.length+8)
  have u : i<6 := by unfold i;unfold phases at l;omega
  rw [Renew.queue,if_neg g,head,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),marked _ e i u,
    (Renew.arm _ _ _ i u).2]

theorem faithful (s : Supply) (f : Renew.Route) (z : Bits) (k p : Nat) (l : p<phases s.later) :
    (Renew.source s f z (phases s.later*k+p)).tape.head?=
      sourceRead s (input s f z) k p := by
  rw [Renew.reached _ _ _ _ _ l,sourceRead]
  cases e : Renew.spin f z k with
  | none =>
    have a := (contact s f z (index s k 0)).mpr (by rwa [(clock _ _ _ (positive _)).1])
    rw [live,a];rfl
  | some y =>
    rw [active e _ (positive _),if_pos rfl]
    exact heads s e p l

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
