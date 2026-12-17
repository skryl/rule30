import Rule30.BlockTrace

/-!
At a fixed position in the array a decoder may lose only a final
segment of its bits. Positions are ordered from east to west. The
proof uses equal-duration controls to translate and separate labels.
-/

namespace Rule30.BlockTrace
open Arithmetic Controlled Controlled.Exact

variable {α : Type} {m p i j : Nat} {d : Tape → α} {x y : Tape}

/-- This bit can change by itself without changing the label. -/
def Blind (d : Tape → α) (j : Nat) := ∀ x, d (put x j true) = d x

/-- We use only durations that are multiples of a fixed positive number. -/
structure Regular (m p : Nat) (d : Tape → α) : Prop where
  loc : Local m d
  pos : 0 < p
  stable : ∀ n, Stable (p*n) d

variable (r : Regular m p d)
include r

theorem Regular.program {f : Transform} (g : Balanced f)
    (a : d x = d y) : d (f x) = d (f y) := by
  let w := g.program.word m
  obtain ⟨b,e⟩ := g.duration m
  change w.length = 2^m*b at e
  let z := w ++ blank (w.length*(p-1))
  have len : z.length = p*w.length := by
    simp only [z,List.length_append,blank,List.length_replicate]
    rw [Nat.add_comm,← Nat.mul_succ, show (p-1).succ = p by have := r.pos; omega,Nat.mul_comm]
  have corr (u : Tape) : d (scan z u) = d (f u) := by
    unfold z
    rw [scan_append,blank_scan,e,Nat.mul_assoc]
    exact (r.loc ((control (false,false)).repeats m _ _)).trans (r.loc (g.program.correct m u))
  rw [← corr,← corr y]
  exact (all_words r.loc (r.stable _) z len x y).mpr a

omit r in
private theorem constant (k : Nat) : Admissible k unit := by
  cases k with
  | zero => exact unit_small
  | succ k => exact no_last unit_small

omit r in
private theorem literal (lt : i < j) : Admissible j (bit i) := by
  match j with
  | 0 => omega
  | 1 => exact bit_small lt
  | j+2 =>
    by_cases l : i < j+1
    · exact no_last (bit_small l)
    · rw [show i = j+1 by omega]
      have e : times (bit (j+1)) unit = bit (j+1) := by funext; simp [times,unit]
      rw [← e]; exact (constant j).top

theorem Regular.flip (a : d x = d y) (j : Nat) :
    d (put x j true) = d (put y j true) :=
  r.program (gateProgram j unit (constant j)) a

/-- Move a pair identified by the decoder to any chosen base point. -/
theorem Regular.translate (a : d x = d y) (z : Tape) :
    d (fun i => x i ^^ z i) = d (fun i => y i ^^ z i) := by
  have aux (n : Nat) : ∃ u v, d u = d v ∧
      (∀ i, u i = (x i ^^ (decide (i<n) && z i))) ∧
      (∀ i, v i = (y i ^^ (decide (i<n) && z i))) := by
    induction n with
    | zero => exact ⟨x,y,a,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨u,v,b,e,f⟩ := ih
      have inc (t : Tape) (i : Nat) :
          put t n (z n) i =
          ((t i ^^ (decide (i<n) && z i)) ^^ (decide (i<n+1) && z i)) := by
        by_cases h : i=n
        · subst i; simp
        · rw [put_other h]
          by_cases a : i<n
          · simp [a,Nat.lt_succ_of_lt a,Bool.xor_assoc]
          · simp [a,show ¬ i<n+1 by omega]
      refine ⟨put u n (z n),put v n (z n),?_,?_,?_⟩
      · cases z n
        · have no (q : Tape) : put q n false = q := by funext; simp [put]
          rwa [no,no]
        · exact r.flip b n
      · intro i
        rw [inc,e]
        simp [Bool.xor_assoc]
      · intro i
        rw [inc,f]
        simp [Bool.xor_assoc]
  obtain ⟨u,v,b,e,f⟩ := aux m
  have eu : d u = d (fun i => x i ^^ z i) :=
    r.loc fun i hi => by simp [e,hi]
  have ev : d v = d (fun i => y i ^^ z i) :=
    r.loc fun i hi => by simp [f,hi]
  exact eu.symm.trans (b.trans ev)

theorem Regular.everywhere (a : d (put x j true) = d x) : Blind d j := by
  intro z
  have e := r.translate a (fun i => x i ^^ z i)
  have l : (fun i => put x j true i ^^ (x i ^^ z i)) = put z j true := by
    funext i
    by_cases h : i = j
    · subst i
      rw [put_here,put_here]
      cases x j <;> cases z j <;> rfl
    · simp [put,h]
  have k : (fun i => x i ^^ (x i ^^ z i)) = z := by
    funext i; simp
  rw [l,k] at e
  exact e

/-- If a pair differs at i, a conditional flip can affect exactly one
member at j. Thus all labels are insensitive at the later position j. -/
theorem Regular.after (a : d x = d y) (b : x i ≠ y i) (lt : i < j) : Blind d j := by
  have c := r.program (gateProgram j _ (literal lt)) a
  change d (put x j (x i)) = d (put y j (y i)) at c
  have no (v : Tape) : put v j false = v := by funext; simp [put]
  cases e : x i <;> cases f : y i <;> rw [e,f] at b c
  · contradiction
  · rw [no] at c
    exact r.everywhere (c.symm.trans a)
  · rw [no] at c
    exact r.everywhere (c.trans a.symm)
  · contradiction

theorem Regular.tail_eq (b : ∀ j, i ≤ j → j < m → Blind d j) (a : Agree i x y) :
    d x = d y := by
  have h (k : Nat) (hk : k ≤ m) : ∃ u, d u = d x ∧ Agree k u y := by
    induction k with
    | zero => exact ⟨x,rfl,fun _ h => nomatch h⟩
    | succ k ih =>
      by_cases l : k < i
      · exact ⟨x,rfl,fun j hj => a j (by omega)⟩
      obtain ⟨u,e,f⟩ := ih (by omega)
      by_cases q : u k = y k
      · refine ⟨u,e,fun j hj => ?_⟩
        by_cases eq : j=k
        · rwa [eq]
        · exact f j (by omega)
      · refine ⟨put u k true,(b k (by omega) hk u).trans e,fun j hj => ?_⟩
        by_cases eq : j=k
        · subst j
          rw [put_here]
          cases r1 : u k <;> cases r2 : y k <;> simp_all only [Bool.xor_true, Bool.not_false,
            Bool.not_true, ne_eq, not_true_eq_false]
        · rw [put_other eq]
          exact f j (by omega)
  obtain ⟨u,e,f⟩ := h m (by omega)
  exact e.symm.trans (r.loc f)

omit r in
/-- Missing any part of the block forces loss of its westernmost bit. -/
theorem Regular.west (width : Regular (m+1) p d) (a : d x = d y)
    (ne : ¬ Agree (m+1) x y) : Blind d m := by
  by_cases h : Agree m x y
  · have dif : x m ≠ y m := by
      intro e
      apply ne
      intro i hi
      by_cases k : i=m
      · rwa [k]
      · exact h _ (by omega)
    apply width.everywhere (x:=x)
    refine Eq.trans (width.loc (y:=y) ?_) a.symm
    intro i hi
    by_cases k : i=m
    · subst i
      rw [put_here]
      cases e : x m <;> cases f : y m <;> rw [e,f] at dif <;> first | rfl | contradiction
    · rw [put_other k]; exact h _ (by omega)
  · unfold Agree at h
    obtain ⟨i,b⟩ := Classical.not_forall.mp h
    exact width.after a (fun e => b (fun _ => e)) (Nat.lt_of_not_ge (fun q =>
      b (fun hi => False.elim (Nat.not_lt_of_ge q hi))))

end Rule30.BlockTrace
