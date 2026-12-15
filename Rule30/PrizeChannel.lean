import Rule30.PrizeThree

/-!
The width-14 channel in L. Hallee's Rule30Open.PeriodTwo.ChannelLanguage,
specialized to 14 bits. A step first drives the right strip by white, then
black, with two free exterior bits. We construct a path in its limit set
for *every* response stream with gaps 3 or 5 and no adjacent threes. In
particular, the permanent restrictions in `Locked` alone cannot exclude
that channel. This construction supplies neither a finite left half nor
a consistent exterior on the infinite right half.
-/

namespace Rule30.Center.Alt.Channel

def tick (c x : Bool) (w : Nat) : Nat :=
  let r := w % 2^14 ||| x.toNat <<< 14
  let v := c.toNat ||| (r <<< 1)
  (v ^^^ ((v >>> 1) ||| (v >>> 2))) % 2^14

def step (w : Nat) (x y : Bool) := tick true y (tick false x w)

def Link (v w : Nat) := ∃ x y, w = step v x y

def Reach (n w : Nat) := ∃ p : Nat → Nat, p n = w ∧ ∀ j < n, Link (p j) (p (j+1))

def InLimit (w : Nat) := ∀ n, Reach n w

def Compatible (r : Nat → Bool) (s : Nat) :=
  ∃ p : Nat → Nat, ∀ j ≥ s,
    InLimit (p j) ∧ Link (p j) (p (j+1)) ∧ (p j).testBit 0 = r j

/-- Each high sample has a successor at distance three or five.
In the first case there is no high sample three steps after that successor. -/
def Isolated (r : Nat → Bool) (s : Nat) :=
  ∀ j ≥ s, r j = true →
    (Gap r j 3 ∧ r (j+6) = false) ∨ Gap r j 5

private def nodes : List Nat :=
  [407,871,15975,9754,2536,13850,7656,11726,16028,9786,2424,9358,92,12650,8554]

private def test (v w : Nat) : Bool :=
  w == step v false false || w == step v true false ||
  w == step v false true || w == step v true true

private theorem test_ok {v w : Nat} (h : test v w = true) : Link v w := by
  simp only [test,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with ((a|b)|c)|d
  · exact ⟨false,false,a⟩
  · exact ⟨true,false,b⟩
  · exact ⟨false,true,c⟩
  · exact ⟨true,true,d⟩

private theorem back : nodes.all (fun w => nodes.any (fun v => test v w)) = true := by
  decide +kernel

private theorem persistent {w : Nat} (mem : w ∈ nodes) : InLimit w := by
  intro n
  induction n generalizing w with
  | zero => exact ⟨fun _ => w, rfl, fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨v,hv,link⟩ := List.any_eq_true.mp (List.all_eq_true.mp back _ mem)
    obtain ⟨p,atV,valid⟩ := ih hv
    refine ⟨fun j => if j ≤ n then p j else w, if_neg (by omega), ?_⟩
    intro j hj
    by_cases lt : j < n
    · simpa [show j ≤ n by omega,show j+1 ≤ n by omega] using valid j lt
    have e : j = n := by omega
    subst j
    simpa [atV,show ¬n+1 ≤ n by omega] using test_ok link

/- The three states at high samples predict a short gap, a long gap
followed by a short gap, and two long gaps respectively. -/
private def color (r : Nat → Bool) (j : Nat) : Fin 3 :=
  if r (j+3) then 0 else if r (j+8) then 1 else 2

private def dist (a : Fin 3) := if a = 0 then 3 else 5

private def allowed (a b : Fin 3) := decide (a = 1 ↔ b = 0)

private def hub (a : Fin 3) := if a = 0 then 407 else if a = 1 then 871 else 15975

private def walk (a b : Fin 3) (j : Nat) : Nat :=
  let path :=
    if a = 0 then
      if b = 1 then [407,9754,2536] else [407,13850,7656]
    else if a = 1 then [871,11726,16028,9786,2424]
    else if b = 1 then [15975,9358,92,12650,2536]
    else [15975,9358,92,8554,7656]
  path.getD j (hub b)

private theorem ends : ∀ a b : Fin 3,
    walk a b 0 = hub a ∧ walk a b (dist a) = hub b := by decide +kernel

private theorem routes : ∀ a b : Fin 3, allowed a b = true →
    ∀ j : Fin 5, j.val < dist a →
      walk a b j.val ∈ nodes ∧
      test (walk a b j.val) (walk a b (j.val+1)) = true ∧
      (walk a b j.val).testBit 0 = decide (j.val = 0) := by decide +kernel

variable {r : Nat → Bool} {s j t : Nat}

private theorem next (iso : Isolated r s) (late : s ≤ j) (hit : r j = true) :
    Gap r j (dist (color r j)) ∧
    allowed (color r j) (color r (j+dist (color r j))) = true := by
  rcases iso j late hit with ⟨g,off⟩|g
  · have peak := g.last
    have clear : r (j+3+3) = false := off
    simp [color,peak,dist,allowed,clear,g]
    split <;> decide
  · have clear := g.zeros (j+3) (by omega) (by omega)
    by_cases h : r (j+8) = true
    · have lateHit : r (j+5+3) = true := h
      simp [color,clear,dist,allowed,h,lateHit,g]
    · have lateOff : r (j+5+3) ≠ true := h
      simp [color,clear,dist,allowed,h,lateOff,g]
      split <;> decide

private def recent (r : Nat → Bool) (s : Nat) : Nat → Nat
  | 0 => s
  | t+1 => if r (t+1) then t+1 else recent r s t

private theorem base (start : r s = true) : recent r s s = s := by
  cases s with
  | zero => rfl
  | succ s => simp [recent,start]

private theorem active (iso : Isolated r s) (start : r s = true) (late : s ≤ t) :
    s ≤ recent r s t ∧ recent r s t ≤ t ∧ r (recent r s t) = true ∧
    t < recent r s t + dist (color r (recent r s t)) := by
  induction late with
  | refl =>
    rw [base start]
    exact ⟨Nat.le_refl _,Nat.le_refl _,start,by unfold dist; split <;> omega⟩
  | @step t late ih =>
    obtain ⟨lo,hi,hit,upper⟩ := ih
    rw [recent]
    split
    · rename_i now
      exact ⟨by omega,Nat.le_refl _,now,by unfold dist; split <;> omega⟩
    · rename_i miss
      have stop := (next iso lo hit).1.last
      refine ⟨lo,by omega,hit,?_⟩
      apply Classical.byContradiction
      intro h
      apply miss
      rwa [show t+1 = recent r s t + dist (color r (recent r s t)) by omega]

private def piece (r : Nat → Bool) (j t : Nat) :=
  walk (color r j) (color r (j+dist (color r j))) (t-j)

/-- The width-14 limit language contains the entire isolated-three language. -/
theorem compatible (iso : Isolated r s) (start : r s = true) : Compatible r s := by
  refine ⟨fun t => piece r (recent r s t) t, ?_⟩
  intro t late
  obtain ⟨lo,hi,hit,upper⟩ := active iso start late
  change InLimit (piece r (recent r s t) t) ∧ Link (piece r (recent r s t) t) (piece r (recent r s (t+1)) (t+1)) ∧ (piece r (recent r s t) t).testBit 0 = r t
  generalize e : recent r s t = j at lo hi hit upper ⊢
  obtain ⟨g,legal⟩ := next iso lo hit
  have bound : t-j < 5 := by unfold dist at upper; split at upper <;> omega
  obtain ⟨mem,link,bit⟩ := routes _ _ legal ⟨t-j,bound⟩ (by dsimp; omega)
  refine ⟨persistent mem,?_,?_⟩
  · rw [recent,e]
    split
    · rename_i now
      have stop : t+1 = j+dist (color r j) := by
        apply Classical.byContradiction
        intro bad
        have := g.zeros (t+1) (by omega) (by omega)
        rw [now] at this
        cases this
      have eq : t-j+1 = dist (color r j) := by omega
      simp only [piece, Nat.sub_self, (ends _ _).1]
      change test _ (walk _ _ (t-j+1)) = true at link
      rw [eq,(ends _ _).2] at link
      rw [stop]
      exact test_ok link
    · simp only [piece,show t+1-j=t-j+1 by omega]
      exact test_ok link
  · apply bit.trans
    change decide (t-j = 0) = r t
    by_cases eq : t = j
    · simp [eq,hit]
    simp [g.zeros t (by omega) upper,show t-j ≠ 0 by omega]

/-- The permanent constraints imply the hypothesis above whenever each
high has a successor. No assumption about the initial row is needed. -/
theorem of_locked (lock : Locked r s)
    (more : ∀ j ≥ s, r j = true → ∃ d, Gap r j d) : Isolated r s := by
  intro j late hit
  obtain ⟨d,g⟩ := more j late hit
  rcases (lock j late).1 d g with rfl|rfl
  · refine Or.inl ⟨g,?_⟩
    obtain ⟨e,h⟩ := more (j+3) (by omega) g.last
    rcases (lock (j+3) (by omega)).1 _ h with rfl|rfl
    · exact False.elim ((lock j late).2.1 ⟨g,h,h.last⟩)
    · exact h.zeros _ (by omega) (by omega)
  · exact Or.inr g

theorem locked_tail {x : Row} {i : Int} {T : Nat} (ph : Phase x i T)
    (lock : Locked (q x i T) s) :
    ∃ u, s ≤ u ∧ u < s+5 ∧ Compatible (q x i T) u := by
  obtain ⟨u,lo,hi,hit⟩ := ph.often s
  have iso := of_locked lock fun _ _ h => ph.next h
  exact ⟨u,lo,hi,compatible (fun j h => iso j (by omega)) hit⟩

end Rule30.Center.Alt.Channel
