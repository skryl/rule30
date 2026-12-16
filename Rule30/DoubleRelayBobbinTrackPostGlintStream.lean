import Rule30.DoubleRelayBobbinTrackPostGlintSwitch

/-! Arbitrary sequences of independent input pairs on one carrier.
All first-active-block and restart conclusions hold without a fixed
upper bound on the number of preceding idle blocks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Gate
set_option Elab.async false

abbrev Data := Nat → Bool × Bool

def seed (w : Data) : Row := fun j =>
  if j<32 then base j else
    let k := (j-32).toNat
    if k%28=0 then !(w (k/28)).1 else
    if k%28=1 then !(w (k/28)).2 else base j

def active (w : Data) (n : Nat) := (w n).1 || (w n).2
def value (w : Data) (n : Nat) := !((w n).1 && (w n).2)

variable {w : Data} {n : Nat}

private theorem idle {j : Int} (q : 32≤j)
    (e : active w ((j-32).toNat/28)=false) : seed w j=base j := by
  simp only [active,Bool.or_eq_false_iff] at e
  rw [seed,if_neg (by omega)]
  dsimp only
  split
  · rw [e.1,same (j:=4) (by omega)]
    decide
  split
  · rw [e.2,same (j:=5) (by omega)]
    decide
  rfl

theorem load (h : ∀i<n,active w i=false) :
    Input (seed w) n (w n).1 (w n).2 := by
  intro j q
  unfold point at *
  by_cases l : j<32
  · rw [seed,if_pos l,if_neg (by omega),if_neg (by omega)]
  by_cases b : (j-32).toNat/28<n
  · rw [idle (by omega) (h _ b),if_neg (by omega),if_neg (by omega)]
  rw [seed,if_neg l]
  dsimp only
  simp only [show (j-32).toNat/28=n by omega,
    show (j-32).toNat%28=0 ↔ j=28+28*↑n+4 by omega,
    show (j-32).toNat%28=1 ↔ j=28+28*↑n+5 by omega]

theorem all_off (h : ∀n,active w n=false) : seed w=base := by
  funext j
  by_cases l : j<32
  · rw [seed,if_pos l]
  exact idle (by omega) (h _)

/-- All NANDs are produced simultaneously, even to the east of
an earlier active block. -/
theorem parallel (w : Data) (n : Nat) :
    run (seed w) 11 (point n-4)=value w n := by
  let x : Row := fun j =>
    if j=point n+4 then !(w n).1 else if j=point n+5 then !(w n).2 else base j
  have h : Input x n (w n).1 (w n).2 := fun _ _ => rfl
  rw [value,←live h]
  apply light_cone
  intro j l r
  unfold point at l r
  unfold x point
  by_cases e : j<32
  · rw [seed,if_pos e,if_neg (by omega),if_neg (by omega)]
  rw [seed,if_neg e]
  dsimp only
  by_cases a : j=28+28*↑n+4
  · rw [if_pos a,if_pos (by omega),show (j-32).toNat/28=n by omega]
  by_cases b : j=28+28*↑n+5
  · rw [if_neg a,if_pos b,if_neg (by omega),if_pos (by omega),
       show (j-32).toNat/28=n by omega]
  rw [if_neg a,if_neg b,if_neg (by omega),if_neg (by omega)]

theorem first (h : ∀i<n,active w i=false) (a : active w n=true) :
    run (seed w) 11 (point n-4)=value w n ∧
    Reports (alarm (seed w)) (date n (value w n)) ∧
    Reports (flip (seed w) n) (date n (!(value w n))) := by
  rw [value,Bool.not_not]
  exact ⟨live (load h),diagnose (load h) a⟩

private theorem min_on (h : active w n=true) :
    ∃k,(∀i<k,active w i=false) ∧ active w k=true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : ∃i<n,active w i=true
    · obtain ⟨i,l,e⟩ := a
      exact ih i l e
    refine ⟨n,?_,h⟩
    intro i l
    cases e : active w i
    · rfl
    exact False.elim (a ⟨i,l,e⟩)

/-- Detection after any restart is equivalent to existence of an
active input block. One row, five fixed sites, no sampling clock. -/
theorem stream (w : Data) (r : Nat) :
    (∃t,r≤t ∧ alarm (seed w) t=true) ↔ ∃n,active w n=true := by
  constructor
  · rintro ⟨t,_,e⟩
    apply Classical.byContradiction
    intro no
    have h : ∀n,active w n=false := by
      intro n
      cases g : active w n
      · rfl
      exact False.elim (no ⟨n,g⟩)
    rw [all_off h,quiet] at e
    contradiction
  rintro ⟨n,g⟩
  obtain ⟨k,b,c⟩ := min_on g
  exact (first b c).2.1.restart r

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Gate
