import Rule30.QuickIslandsGroveAlarm

/-! External correspondence of all source rows, including every
command after the final test. Physical firing does not consult
the clock. -/
namespace Rule30.Quick.Islands.Grove

/-- Last command boundary up to n at which at most r bits
have been written. Several consecutive empty writes can tie. -/
def boundary (w : Data) (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if distance w (n+1)≤r then n+1 else boundary w r n

theorem bounds (w : Data) (r n : Nat) :
    boundary w r n≤n ∧ distance w (boundary w r n)≤r ∧
      ∀ i≤n,distance w i≤r → i≤boundary w r n := by
  induction n with
  | zero =>
    change 0≤0 ∧ 0≤r ∧ ∀ i≤0,distance w i≤r → i≤0
    exact ⟨Nat.le_refl _,Nat.zero_le _,fun _ h _ => h⟩
  | succ n ih =>
    rw [boundary]
    split
    · exact ⟨Nat.le_refl _,by assumption,fun _ h _ => h⟩
    refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,?_⟩
    intro i h e
    have a : i≠n+1 := by rintro rfl;contradiction
    exact ih.2.2 _ (by omega) e

def origin (w : Data) (r : Nat) := boundary w r w.length

theorem previous (w : Data) (r : Nat) : distance w (origin w r)≤r := (bounds w r _).2.1

theorem ordered (w : Data) (r s : Nat) (h : r≤s) : origin w r≤origin w s :=
  (bounds w s _).2.2 _ (bounds _ _ _).1 (Nat.le_trans (previous w _) h)

theorem exact_origin {w : Data} {i : Nat} (l : i<w.length) (c : cell w i=.test) :
    origin w (distance w i+9)=i := by
  have a := bounds w (distance w i+9) w.length
  have b := a.2.2 i (by omega) (by omega)
  have q : origin w (distance w i+9)≤w.length := a.1
  by_cases h : origin w (distance w i+9)≤i
  · exact Nat.le_antisymm h b
  have e := (order w (i+1) _ (by omega) q).1
  have := previous w (distance w i+9)
  rw [advance l c] at e
  omega

def extra (D : Layout) (d : Nat) (w : Data) (r : Nat) :=
  fire D d w (origin w r)-9+(r-distance w (origin w r))

def clock (D : Layout) (d : Nat) (w : Data) (j : Nat) :=
  if j<ready d w.length then j else extra D d w (j-ready d w.length)

theorem goes (D : Layout) (d : Nat) (w : Data) (r s : Nat) (h : r<s) :
    extra D d w r<extra D d w s := by
  have a := ordered w r s (Nat.le_of_lt h)
  have b := order w _ _ a (bounds w s w.length).1
  have c := step D d w _ _ a
  have l := previous w r
  have u := previous w s
  have g := margin D d w (origin w r)
  unfold extra
  omega

theorem zero (D : Layout) (d : Nat) (w : Data) : clock D d w 0=0 := by
  rw [clock,if_pos (by unfold ready;omega)]

theorem forward (D : Layout) (d : Nat) (w : Data) (i j : Nat) (l : i<j) :
    clock D d w i<clock D d w j := by
  rw [clock,clock]
  by_cases b : j<ready d w.length
  · rw [if_pos b,if_pos (by omega)];omega
  rw [if_neg b]
  by_cases a : i<ready d w.length
  · rw [if_pos a,extra]
    have := margin D d w (origin w (j-ready d w.length))
    omega
  rw [if_neg a]
  exact goes D d w _ _ (by omega)

theorem injective (D : Layout) (d : Nat) (w : Data) (i j : Nat)
    (e : clock D d w i=clock D d w j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := forward D d w _ _ l;omega
  · exact l
  have := forward D d w _ _ l;omega

theorem sync (D : Layout) (d : Nat) {w : Data} {i : Nat}
    (l : i<w.length) (c : cell w i=.test) :
    clock D d w (command d w i)=fire D d w i := by
  rw [clock,command,if_neg (by omega),extra,
    show ready d w.length+distance w i+9-ready d w.length=distance w i+9 by omega,
    exact_origin l c]
  have := margin D d w i
  omega

theorem exact (D : Layout) (d : Nat) (w : Data) (t : Nat) :
    watch.fires (run (D.install (coded d w)) t) ↔
      ∃ j,target.marked (source d w j) ∧ t=clock D d w j := by
  rw [observe]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,(classified _ _ _).mpr ⟨i,h,rfl⟩,(sync D d h.1 h.2.1).symm⟩
  rintro ⟨j,h,rfl⟩
  obtain ⟨i,g,rfl⟩ := (classified _ _ _).mp h
  exact ⟨i,g,sync D d g.1 g.2.1⟩

end Rule30.Quick.Islands.Grove
