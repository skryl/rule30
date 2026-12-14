import Rule30.RecurrentAppendStep

/-!
One intervention, arbitrarily many subsequent allocations. The
older records survive. At the addressed record only the chosen
cell changes. The low write changes both cells of every future
pair. A high edit affects neither cell of any future pair.
-/
namespace Rule30.Recurrent.Append

def future (x : Row) (m i : Nat) : Nat → Row
  | 0 => x
  | k+1 => advanceRow (future x m i k) m (i+k)

theorem ordinary (ps : List Dual.Command) (a b : Bool) (i k : Nat) :
    future (panel ps a b i) ps.length i k = panel ps a b (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [future,ih,show i+(k+1)=i+k+1 by omega,next,advanceRow]

variable {x : Row} {m i : Nat} {w g : Bool}

theorem future_blank (h : Line.Blank x) (m i k : Nat) : Line.Blank (future x m i k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.future _

theorem persists (h : Line.Blank x) {k j : Nat} (m i n : Nat)
    (late : k ≤ n) (old : j ≤ i+k) (u : Bool) :
    future x m i n (address m j u) = future x m i k (address m j u) := by
  induction late with
  | refl => rfl
  | @step n le ih =>
    change k ≤ n at le
    rw [future,keep (future_blank h m i n) _ _ _ (by omega),ih]

theorem history (h : Line.Blank x) (m i n j : Nat) (le : j ≤ i) (u v : Bool) :
    future (mark x m i true v) m i n (address m j u) =
      (future x m i n (address m j u) ^^ decide (j=i ∧ u=v)) := by
  rw [persists (mark_blank h _ _ _ _) m i n (Nat.zero_le _) le,
    persists h m i n (Nat.zero_le _) le,future,future]
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · rw [earlier_mark _ _ _ _ _ lt,decide_eq_false (by omega),Bool.xor_false]
  · subst j
    rw [read_mark]
    simp

theorem Live.later (r : Live x m i w g) (e v : Bool) (k : Nat) :
    ∃ u, Live (future (mark x m i e v) m i (k+1)) m (i+k+1) u (g ^^ (e && !v)) := by
  induction k with
  | zero => exact ⟨_,r.step e v⟩
  | succ k ih =>
    obtain ⟨u,s⟩ := ih
    have a := s.step false false
    rw [mark,if_neg (by decide : ¬false=true),Bool.false_and,Bool.xor_false] at a
    exact ⟨_,a⟩

theorem Live.after (r : Live x m i w g) (v : Bool) (n j : Nat)
    (gt : i < j) (le : j ≤ i+n) (u : Bool) :
    future (mark x m i true v) m i n (address m j u) =
      (future x m i n (address m j u) ^^ !v) := by
  obtain ⟨k,rfl⟩ : ∃ k, j=i+k+1 := ⟨j-i-1,by omega⟩
  obtain ⟨a,h⟩ := r.later true v k
  obtain ⟨b,p⟩ := r.later false v k
  rw [mark,if_neg (by decide : ¬false=true),Bool.false_and,Bool.xor_false] at p
  have eq : a=b := by have q := h.phase.symm.trans p.phase;injection q
  subst b
  rw [persists (mark_blank r.blank _ _ _ _) m i n (by omega : k+1 ≤ n) (by omega),
    persists r.blank m i n (by omega : k+1 ≤ n) (by omega)]
  have d := h.output
  have e := p.output
  have relation (w g v : Bool) :
      result w (carries (g ^^ (true && !v)) w) =
       ((result w (carries g w)).1 ^^ !v, (result w (carries g w)).2 ^^ !v) := by
    cases w <;> cases g <;> cases v <;> rfl
  rw [relation,← e] at d
  cases u
  · exact congrArg Prod.fst d
  · exact congrArg Prod.snd d

/-- The complete diagnostic footprint at a checkpoint. The reference
row is the unaltered autonomous computation from the finite seed. -/
theorem footprint (ps : List Dual.Command) (a b : Bool) (i n j : Nat)
    (fresh : ps.length ≤ i) (old : j ≤ i+n) (v u : Bool) :
    let x := panel ps a b i
    let y := toggle x (address ps.length i v)
    let changed := if j ≤ i then decide (j=i ∧ u=v) else !v
    future y ps.length i n (address ps.length j u) =
      (panel ps a b (i+n) (address ps.length j u) ^^ changed) := by
  dsimp only
  rw [← ordinary]
  by_cases le : j ≤ i
  · rw [if_pos le]
    exact history (blank _ _ _ _) _ _ _ _ le _ _
  · rw [if_neg le]
    have k : kind ps.length i = .add (decide ((i-ps.length)%2=1)) := if_neg (by omega)
    exact (start_live ps a b i k).after v _ _ (by omega) old _

end Rule30.Recurrent.Append
