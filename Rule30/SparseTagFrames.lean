import Rule30.SparseTagDeadline

/-!
Live frame numbers. On a positive tape a live frame begins before
the command deadline. A non-reporting frame with a later report
must consume at least one command. Empty inputs still have one
padded cell, so frame width always gives a lower bound on age.
-/
namespace Rule30.SparseTag

abbrev Frame := target.Frame

def stage (w : Bits) : Nat → Frame
  | 0 => target.start w
  | n+1 => target.advance (stage w n)

def prior (w : Bits) (d : Nat) := ∀ j<d, ¬target.reports (stage w j)

theorem past {w : Bits} {d : Nat} (p : prior w d) (q : ¬target.reports (stage w d)) :
    prior w (d+1) := by
  intro j l
  by_cases h : j=d
  · rw [h];exact q
  exact p _ (by omega)

theorem shiftFrame (s : Frame) {k : Nat} (h : Due (target.source s) k)
    (q : ¬target.reports s) : Due (target.source (target.advance s)) (k-1) := by
  let c := target.source s
  have spec := target.pass_spec s
  have a : c.tape≠[] := by
    intro e
    have f : c=atPhase c.phase [] := by
      show c=atPhase _ _
      rw [←e]
      rfl
    have u : Due (atPhase c.phase []) k := f ▸ (show Due c k from h)
    obtain ⟨j,_,m⟩ := u
    exact drained _ ⟨j,m⟩
  obtain ⟨i,l,m⟩ := h
  have pos : 0<c.tape.length := by cases e : c.tape with
    | nil => exact (a e).elim
    | cons => exact Nat.zero_lt_succ _
  have g : c.tape.length≤i :=
    Nat.le_of_not_gt fun t => q (spec.2.mpr ⟨i,t,m⟩)
  refine ⟨i-c.tape.length,by omega,?_⟩
  rw [←spec.1]
  change Mark (At (At c c.tape.length) (i-c.tape.length))
  rw [←plus,Nat.add_sub_of_le g]
  exact m

theorem viaFrames {w : Bits} {d : Nat} (p : prior w d)
    (h : Reaches (CTS.initial program w)) :
    Due (target.source (stage w d)) (deadline w.length-d) := by
  induction d with
  | zero =>
    rw [stage,target.source_start,Nat.sub_zero]
    exact (due w).mp h
  | succ d ih =>
    rw [stage,←Nat.sub_sub]
    exact shiftFrame _ (ih fun j a => p j (by omega)) (p _ (by omega))

theorem boundedDepth {w : Bits} {d : Nat} (p : prior w d)
    (h : Reaches (CTS.initial program w)) : d<deadline w.length := by
  obtain ⟨i,l,_⟩ := viaFrames p h
  omega

theorem reachesAt {w : Bits} {d : Nat} (h : target.reports (stage w d)) :
    Reaches (CTS.initial program w) := by
  have e : ∀ j, stage w j=iterateSource target.advance (target.start w) j := by
    have u (s : Frame) (n : Nat) : iterateSource target.advance s (n+1)=
        target.advance (iterateSource target.advance s n) := by
      induction n generalizing s with
      | zero => rfl
      | succ n ih => exact ih _
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [stage,ih,u]
  have a := (target.reach_iff (target.start w)).mpr ⟨d,by rw [←e];exact h⟩
  rw [target.source_start] at a
  exact a

def cells (n d : Nat) := 7^d * max 1 n

theorem width (w : Bits) (d : Nat) : (stage w d).cells.length=cells w.length d := by
  induction d with
  | zero =>
    simp only [stage,Plan.Target.start,cells,Nat.pow_zero,Nat.one_mul]
    exact Plan.pack_length (Nat.le_max_right ..)
  | succ d ih =>
    rw [stage,Plan.Target.advance,target.size,ih]
    change 7*cells _ _=_
    rw [cells,cells,Nat.pow_succ',Nat.mul_assoc]

end Rule30.SparseTag
