import Rule30.DoubleRelayBobbinTrackHeddleSettleHandoff

/-! The full all-tick site-2 law, including the first marker and all
later markers, for an initial input at site 392. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
set_option Elab.async false

/-- Timing is used only to describe the output. -/
def panel (b : Bool) (t : Nat) :=
  if b ∨ t<847 then Hold.out false t
  else if t<858 then (reg .rise).testBit (t-847)
  else Hold.out true t

private theorem stage (east : Row) (b : Bool) (n : Nat) (l : 8≤n) :
    Profile (board east b) n (if b ∨ n<77 then .wait else if n=77 then .rise else .held) := by
  obtain ⟨s,g⟩ := profile (ready east b) l
  have a := (g 0 (by decide)).1
  have z := (g 11 (by decide)).1
  rw [Nat.add_zero,output _ _ _ (by omega)] at a
  rw [show 11*n+11=11*(n+1) by omega,output _ _ _ (by omega)] at z
  suffices s=(if b ∨ n<77 then .wait else if n=77 then .rise else .held) by
    rw [←this]
    exact g
  cases b
  · rcases (show n<77 ∨ n=77 ∨ 78≤n by omega) with e|e|e
    · rw [if_pos (Or.inr e)]
      rw [decide_eq_false (by omega : ¬78≤n)] at a
      rw [decide_eq_false (by omega : ¬78≤n+1)] at z
      cases s <;> first | rfl | contradiction
    · subst n
      cases s <;> first | rfl | contradiction
    rw [if_neg (by simp; omega),if_neg (by omega)]
    rw [decide_eq_true e] at a
    cases s <;> first | rfl | contradiction
  rw [if_pos (Or.inl rfl)]
  cases s <;> first | rfl | contradiction

theorem trace (east : Row) (b : Bool) (t : Nat) :
    run (board east b) t 2=panel b t := by
  let n := t/11
  let j := t%11
  have e : t=11*n+j := by unfold n j;omega
  have p : j<11 := by unfold j;omega
  conv => lhs;rw [e]
  by_cases h : n<8
  · rw [early _ _ h p,panel,if_pos (Or.inr (by omega))]
    simp [Hold.out,j]
  rw [(stage east b n (by omega) j (by omega)).1,panel]
  by_cases d : b ∨ n<77
  · rw [if_pos d,if_pos (show b ∨ t<847 by rcases d with d|d;exact Or.inl d;exact Or.inr (by omega))]
    rfl
  rw [if_neg d,if_neg (show ¬(b ∨ t<847) by intro q;apply d;exact q.imp_right (fun e => by omega))]
  have v : ¬n<77 := fun h => d (Or.inr h)
  by_cases k : n=77
  · rw [if_pos k,if_pos (by omega),show t-847=j by omega]
  rw [if_neg k,if_neg (by omega)]
  have y : ∀u : Fin 11,(reg .held).testBit u.val=(0x3fd : Nat).testBit u.val :=
    by decide +kernel
  exact y ⟨j,p⟩

private instance (v : Nat → Bool) (j : Nat) : Decidable (Hold.hit v j) := by
  unfold Hold.hit
  infer_instance

private theorem harmonic (b : Bool) (t : Nat) :
    Hold.hit (Hold.out b) t ↔ b=true ∧ t%11=0 := by
  have a : ∀b : Bool,∀u : Fin 11,Hold.hit (Hold.out b) u.val ↔ b=true ∧ u.val=0 :=
    by decide +kernel
  simpa only [Hold.hit,Hold.out,Nat.mod_mod,Nat.mod_add_mod] using a b ⟨t%11,by omega⟩

/-- Scan the one stationary column for 1011 at every possible offset. -/
theorem alarm (east : Row) (b : Bool) (t : Nat) :
    Hold.hit (fun i => run (board east b) i 2) t ↔ b=false ∧ 858≤t ∧ t%11=0 := by
  rw [show (fun i => run (board east b) i 2)=panel b from funext (trace east b)]
  cases b
  · simp only [Bool.false_eq_true, true_and]
    by_cases h : t+3<847
    · have g := harmonic false t
      simp only [Hold.hit,panel,Bool.false_eq_true,false_or,if_pos h,
        if_pos (by omega : t<847),if_pos (by omega : t+1<847),if_pos (by omega : t+2<847),
        show ¬858≤t by omega,false_and] at g ⊢
      exact g
    by_cases k : 858≤t
    · have g := harmonic true t
      simp only [Hold.hit,panel,Bool.false_eq_true,false_or,k,true_and,
        if_neg (by omega : ¬t<847),if_neg (by omega : ¬t+1<847),
        if_neg (by omega : ¬t+2<847),if_neg h,if_neg (by omega : ¬t<858),
        if_neg (by omega : ¬t+1<858),if_neg (by omega : ¬t+2<858),
        if_neg (by omega : ¬t+3<858)] at g ⊢
      exact g
    have z : ∀j : Fin 14, ¬Hold.hit (panel false) (844+j.val) := by decide +kernel
    have a := z ⟨t-844, by omega⟩
    rw [show 844+(⟨t-844,by omega⟩ : Fin 14).val=t by simp;omega] at a
    simp [k,a]
  rw [show panel true=Hold.out false by funext j;simp [panel]]
  simp [harmonic]

theorem first (east west : Row) :
    (∀t, t<853 → run (board east true) t 2=run (board west false) t 2) ∧
    run (board east true) 853 2=true ∧ run (board west false) 853 2=false := by
  simp only [trace]
  refine ⟨?_,by decide,by decide⟩
  intro t h
  by_cases e : t<847
  · simp [panel,e]
  have z : ∀i : Fin 6,panel true (847+i.val)=panel false (847+i.val) := by decide +kernel
  have a := z ⟨t-847,by omega⟩
  rw [show 847+(⟨t-847,by omega⟩ : Fin 6).val=t by simp;omega] at a
  exact a

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
