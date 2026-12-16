import Rule30.DoubleRelayBobbinTrackSymbols

/-! A lane is determined up to an irrelevant alternative by the suffix yet
to be processed. Even total parity makes the parity of a suffix equal to
that of the preceding prefix. For a broadcast the two possible lanes after
the last flag distinguish receipt of a signal from its absence. -/
namespace Rule30.DoubleRelay.Bobbin.Track

set_option Elab.async false
variable {α : Type} {c : Controller α} {l : Lane} {b : Bool} {k : Kind}
  {w : List α} {x : α}

def SuffixLane (c : Controller α) (k : Kind) (b : Bool) (l : Lane) (w : List α) : Prop :=
  match k with
  | .halt => l = (if b then .stop else .rest)
  | .localStep => l = .even
  | .prefix => l = (if count c w % 2 = 1 then .odd else .even)
  | .broadcast => count c w ≤ 1 ∧
      (if w.any c.flag then l = .before else l = .even ∨ l = .after)

def suffixWord (c : Controller α) (k : Kind) (l : Lane) (w : List α) : List α :=
  match k with
  | .halt => []
  | .localStep => w.flatMap (c.output false)
  | .prefix => sweep c (decide (l = .odd)) w
  | .broadcast => w.flatMap (c.output (l == .before || l == .after))

theorem suffix_entry (h : Ready c w) :
    SuffixLane c (kind c w) true (entry c w) w := by
  unfold entry
  cases u : kind c w with
  | halt | localStep => rfl
  | «prefix» => simp [SuffixLane, h.2.2.1 u]
  | broadcast =>
    cases f : w.any c.flag <;> simp [SuffixLane, h.2.2.2 u, f]

theorem suffix_step (c : Controller α) (w : List α) :
    suffixWord c (kind c w) (entry c w) w = step c w := by
  unfold entry step
  cases kind c w <;> cases w.any c.flag <;> rfl

theorem suffix_end (h : SuffixLane c k false l []) :
    l = .even ∨ l = .after ∨ l = .rest := by
  cases k <;> simp [SuffixLane, count] at h <;> try simp [h]
  exact h.elim Or.inl (fun r => Or.inr (.inl r))

theorem suffix_empty (c : Controller α) (k : Kind) (l : Lane) :
    suffixWord c k l [] = [] := by
  cases k <;> rfl

private theorem count_head (c : Controller α) (x : α) (w : List α) :
    count c (x :: w) = count c w + (if c.flag x then 1 else 0) := by
  cases f : c.flag x <;> simp [count, f]

private theorem quiet (h : count c w = 0) : w.any c.flag = false := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases f : c.flag x <;> simp [count_head, f] at h
    simp [f, ih h]

theorem suffix_cons (u : c.kind x = k) (h : SuffixLane c k b l (x::w)) :
    legal c l (.cell b x) ∧ legal c l (.shadow x) ∧
    SuffixLane c k false (next c l (.cell b x)) w ∧
    (k ≠ .halt → suffixWord c k l (x::w) =
      c.output (signal c l x) x ++ suffixWord c k (next c l (.cell b x)) w) := by
  cases k with
  | halt =>
    cases b <;> simp [SuffixLane] at h <;> subst l <;>
      simp [legal, ok, SuffixLane, next, u]
  | localStep =>
    simp [SuffixLane] at h
    subst l
    simp [legal, ok, SuffixLane, next, suffixWord, signal, u]
  | «prefix» =>
    cases f : c.flag x
    · by_cases a : count c w % 2 = 1 <;>
        simp [SuffixLane, count_head, f, a] at h <;> subst l <;>
        simp [legal, ok, SuffixLane, next, suffixWord, signal, u, f, a, sweep]
    · have r : (count c w + 1) % 2 = 1 ↔ ¬ count c w % 2 = 1 := by omega
      by_cases a : count c w % 2 = 1 <;>
        simp [SuffixLane, count_head, f, r, a] at h <;> subst l <;>
        simp [legal, ok, SuffixLane, next, suffixWord, signal, u, f, a, sweep]
  | broadcast =>
    cases f : c.flag x
    · cases a : w.any c.flag <;> simp [SuffixLane, count_head, f, a] at h
      · rcases h with ⟨le,rfl|rfl⟩ <;>
          simp [legal, ok, SuffixLane, next, suffixWord, signal, u, f, a, le]
      · rcases h with ⟨le,rfl⟩
        simp [legal, ok, SuffixLane, next, suffixWord, signal, u, f, a, le]
    · simp [SuffixLane, count_head, f] at h
      rcases h with ⟨le,rfl⟩
      have q : count c w = 0 := by omega
      simp [legal, ok, SuffixLane, next, suffixWord, signal, u, f, q, quiet q]

end Rule30.DoubleRelay.Bobbin.Track
