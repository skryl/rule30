import Rule30.BobbinLogicTailPrimeEpochSwitchStripGate
import Rule30.Plan.Pinned

/-! Both boundaries move east. The canonical active interval eventually
exceeds any given width at every later tick. There is no adaptive
intervention at either boundary. -/
namespace Rule30.WriteChain.Strip
open Plan.Pinned (nine pin_of_alternating)

theorem place_mono (w : Word) {s t : Nat} (e : s≤t) : place w s≤place w t := by
  induction t with
  | zero => rw [show s=0 by omega]; exact Nat.le_refl _
  | succ t ih =>
    by_cases h : s≤t
    · specialize ih h
      rw [place]
      omega
    rw [show s=t+1 by omega]; exact Nat.le_refl _

theorem advance {w : Word} (h : normal w) (t : Nat) : place w t<place w (t+9) := by
  let j : Int := 2*↑(place w t)
  have a := running w t
  have p : Plan.Pinned.Alternating (run (seed w) t) j := by
    refine ⟨(a.1 _ (by exact Int.le_refl _)).trans (high _),?_⟩
    intro i l
    rw [a.1 _ (by dsimp [j] at l;omega),a.1 _ l,alternating.left]
  have z := nine (pin_of_alternating p)
  rw [←run_add] at z
  have le := place_mono w (show t≤t+9 by omega)
  apply Classical.byContradiction
  intro c
  have b := (running w (t+9)).first (h.always _)
  rw [show place w (t+9)=place w t by omega,low,alternating.two,high] at b
  exact b.elim (fun u => u z.1) (fun u => u z.2)

theorem traverses {w : Word} (h : normal w) (k : Nat) : k≤place w (9*k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.mul_succ]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (advance h _))

variable {v : Word}

private theorem passed (r : Root v) (w : Word) :
    ∃m,∀t,m≤t → evolve v t≠w := by
  by_cases e : ∃n,evolve v n=w
  · obtain ⟨n,rfl⟩ := e
    refine ⟨n+1,fun t l h => ?_⟩
    have u := (r.unique r h).1
    omega
  exact ⟨0,fun t _ h => e ⟨t,h⟩⟩

private theorem past (r : Root v) (a : Word) (k : Nat) :
    ∃m,∀t,m≤t → ∀w : Word,w.length≤k → evolve v t≠a++w := by
  induction k generalizing a with
  | zero =>
    obtain ⟨n,h⟩ := passed r a
    refine ⟨n,fun t l w p => ?_⟩
    have e : w=[] := List.eq_nil_of_length_eq_zero (by omega)
    simpa [e] using h t l
  | succ k ih =>
    obtain ⟨n,h⟩ := passed r a
    obtain ⟨s,b⟩ := ih (a++[false])
    obtain ⟨r1,c⟩ := ih (a++[true])
    refine ⟨n+s+r1,fun t l w p => ?_⟩
    cases w with
    | nil => simpa using h t (by omega)
    | cons x w =>
      rw [List.length_cons] at p
      cases x with
      | false => simpa using b t (by omega) w (by omega)
      | true => simpa using c t (by omega) w (by omega)

theorem Root.growing (r : Root v) (k : Nat) :
    ∃m,∀t,m≤t → k<(evolve v t).length := by
  obtain ⟨m,h⟩ := past r [] k
  refine ⟨m,fun t l => ?_⟩
  apply Classical.byContradiction
  intro c
  exact h t l (evolve v t) (by omega) rfl

theorem Root.interior (r : Root v) (k : Nat) :
    ∃m,∀t,m≤t → k≤place v t ∧ 2*place v t+k<t := by
  obtain ⟨m,h⟩ := r.growing (v.length+k)
  refine ⟨m+9*k,fun t l => ⟨Nat.le_trans (traverses r.1 k)
    (place_mono _ (by omega)),?_⟩⟩
  have a := width v t
  have b := h t (by omega)
  omega

end Rule30.WriteChain.Strip
