import Rule30.QuickIslandsRingObserve

/-! External time correspondence. It uses the source positions
of the appendants. Neither the physical row nor its detector
calls these functions. -/
namespace Rule30.Quick.Islands.Ring.Tag

/-- Last command boundary up to n at which at most r bits
have been written. Several consecutive empty writes can tie. -/
def boundary (w : Tape) (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if prefixSize w (n+1)≤r then n+1 else boundary w r n

theorem bounds (w : Tape) (r n : Nat) :
    boundary w r n≤n ∧ prefixSize w (boundary w r n)≤r ∧
      ∀ i≤n,prefixSize w i≤r → i≤boundary w r n := by
  induction n with
  | zero =>
    change 0≤0 ∧ 0≤r ∧ ∀ i≤0,prefixSize w i≤r → i≤0
    exact ⟨Nat.le_refl _,Nat.zero_le _,fun _ h _ => h⟩
  | succ n ih =>
    rw [boundary]
    split
    · exact ⟨Nat.le_refl _,by assumption,fun _ h _ => h⟩
    refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,?_⟩
    intro i h e
    have a : i≠n+1 := by rintro rfl;contradiction
    exact ih.2.2 _ (by omega) e

def origin (w : Tape) (r : Nat) := boundary w r w.length

theorem previous (w : Tape) (r : Nat) : prefixSize w (origin w r)≤r := (bounds w r _).2.1

theorem ordered (w : Tape) (r s : Nat) (h : r≤s) : origin w r≤origin w s :=
  (bounds w s _).2.2 _ (bounds _ _ _).1 (Nat.le_trans (previous w _) h)

theorem origin_in (w : Tape) (r : Nat) (l : r<(payload w).length) :
    origin w r<w.length ∧ r<prefixSize w (origin w r+1) := by
  have a := bounds w r w.length
  change origin w r≤w.length ∧ _ at a
  have b : origin w r<w.length := by
    have t := previous w r
    by_cases q : origin w r=w.length
    · rw [q,endSize] at t;omega
    omega
  refine ⟨b,?_⟩
  by_cases q : r<prefixSize w (origin w r+1)
  · exact q
  have p : origin w r+1≤origin w r := a.2.2 _ b (by omega)
  omega

theorem origin_at {w : Tape} {i : Nat} (l : i<w.length) (b : bit w i=true) :
    origin w (address w i)=i := by
  have m := bounds w (address w i) w.length
  have q := fits l b
  have a : i≤origin w (address w i) := m.2.2 i (by omega) q.1
  by_cases e : origin w (address w i)≤i
  · exact Nat.le_antisymm e a
  have g := (bound w (i+1) (origin w (address w i)) (by omega) m.1).1
  have := previous w (address w i)
  omega

def duringPayload (w : Tape) (r : Nat) :=
  whenLater w (origin w r)+r-address w (origin w r)

def delay (k : Nat) := 24+17*(k/12)+k%12+k%12/6

def clock (w : Tape) (j : Nat) :=
  if j=0 then 0
  else if j<w.length then whenDirect j
  else if j<final w then duringPayload w (j-w.length)
  else cutoff w+delay (j-final w)

theorem grows (w : Tape) (r s : Nat) (a : r<s) :
    duringPayload w r<duringPayload w s := by
  have m := ordered w r s (Nat.le_of_lt a)
  have b := bound w _ _ m (bounds w s w.length).1
  have h := previous w r
  have g := previous w s
  unfold duringPayload whenLater address
  by_cases e : origin w r=origin w s
  · rw [e]
    unfold lead
    split <;> omega
  have c (i : Nat) : lead i≤3 := by unfold lead;split <;> omega
  have := c (origin w r)
  have := c (origin w s)
  omega

theorem within (w : Tape) (r : Nat) (l : r<(payload w).length) :
    ready w<duringPayload w r ∧ duringPayload w r<cutoff w := by
  obtain ⟨h,k⟩ := origin_in w r l
  have b := (bound w (origin w r) (origin w r+1) (by omega) h).2
  have := previous w r
  unfold duringPayload cutoff whenLater address lead
  split <;> omega

theorem later_eq {w : Tape} {i : Nat} (h : Later w i) :
    clock w (w.length+address w i)=whenLater w i := by
  have a := h.1
  have b := inside h.1 h.2.1
  rw [clock,if_neg (by omega),if_neg (by omega),if_pos (by unfold final;omega),
    Nat.add_sub_cancel_left,duringPayload,origin_at h.1 h.2.1,Nat.add_sub_cancel]

theorem direct_eq {w : Tape} {i : Nat} (h : Direct w i) :
    clock w i=whenDirect i := by
  rw [clock,if_neg (by have := h.2.1;omega),if_pos h.1]

theorem cycle_eq {w : Tape} {k : Nat} (h : k%6=2) :
    clock w (final w+k)=cutoff w+delay k := by
  rw [clock,if_neg (by omega),if_neg (by unfold final;omega),if_neg (by omega),
    Nat.add_sub_cancel_left]

theorem delay_signal {k : Nat} (h : k%6=2) : signal (delay k) := by
  unfold signal delay
  rcases (show k%12=2 ∨ k%12=8 by omega) with e|e <;> omega

theorem cycles {r : Nat} (h : signal r) : ∃ k,k%6=2 ∧ r=delay k := by
  unfold signal at h
  rcases h with ⟨a,g|g⟩
  · exact ⟨12*((r-26)/17)+2,by omega,by unfold delay;omega⟩
  exact ⟨12*((r-26)/17)+8,by omega,by unfold delay;omega⟩

end Rule30.Quick.Islands.Ring.Tag
