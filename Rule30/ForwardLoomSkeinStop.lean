import Rule30.ForwardLoomSkeinTriple

/-! Distinguish a change of phase from the erasure of the running
stream. Only the latter causes the periodic loss of a high. -/
namespace Rule30.ForwardLoom.Skein
open HiddenTile.Holly.Home.Nine

variable {x : Row}

theorem Contact.column (g : Contact x) (r : Fin 4) (t : Nat) :
    changed x r t sensor=run (board (target r)) t sensor := by
  have h := starts (target r)
  by_cases e : t<period*pin r
  · rw [changed,if_pos e]
    by_cases a : target r=1
    · rw [a] at h ⊢
      apply Decidable.byContradiction
      intro z
      obtain ⟨n,l⟩ := (h.loss g.1 (by decide) t).mp (Ne.symm z)
      have v : pin r=15 :=
        (show ∀i : Fin 4,target i=1 → pin i=15 by decide +kernel) r a
      unfold period at e;unfold stride at l
      omega
    exact g.1.same h (iff_of_false (by decide) a) t
  have a := Aligned.after h (pin r)
  rw [Nat.zero_add,orbit] at a
  rw [changed,if_neg e,Seven.commonTrace (g.switch r) a,←run_add,
    Nat.add_sub_of_le (by omega)]

theorem Contact.loss (g : Contact x) (r : Fin 4) (t : Nat) :
    changed x r t sensor≠run x t sensor ↔ r=3 ∧ missing t := by
  rw [g.column]
  by_cases l : r=3
  · rw [l]
    exact ((starts 1).loss g.1 (by decide) t).trans (by simp)
  have e : target r≠1 :=
    (show ∀j : Fin 4,j≠3 → target j≠1 by decide +kernel) r l
  rw [(starts (target r)).same g.1 (iff_of_false e (by decide))]
  simp [l]

theorem Contact.spatial (g : Contact x) (r : Fin 4) (t : Nat) :
    detector.fires (changed x r t) ↔ dates (target r) t := by
  have h := starts (target r)
  by_cases e : t<period*pin r
  · rw [changed,if_pos e]
    apply iff_of_false (g.1.live (by decide) t).2
    rintro ⟨a,n,l⟩
    have v : pin r=15 :=
      (show ∀i : Fin 4,target i=1 → pin i=15 by decide +kernel) r a
    unfold period at e;unfold stride at l
    omega
  have a := Aligned.after h (pin r)
  rw [Nat.zero_add,orbit] at a
  rw [changed,if_neg e,Seven.commonDetector (g.switch r) a,←run_add,
    Nat.add_sub_of_le (by omega),(h.alarm _).2]

def beginAt (n : Nat) := 2260808*(n+1)
def experiment (x : Row) (n : Nat) (r : Fin 4) (t : Nat) :=
  if t<beginAt n then run x t else changed (run x (beginAt n)) r (t-beginAt n)
def vertical (z : Nat → Row) (t : Nat) := ∀u,u<4096 → z (t+u) sensor=beat 0 u

theorem Ready.failures (g : Ready x 0) (n : Nat) (r : Fin 4) (t : Nat) :
    experiment x n r t sensor≠run x t sensor ↔
      r=3 ∧ ∃k,t=beginAt n+(stride*k+198030) := by
  by_cases e : t<beginAt n
  · rw [experiment,if_pos e]
    exact iff_of_false (by simp) (by rintro ⟨_,k,a⟩;omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [experiment,if_neg e,Nat.add_sub_cancel_left,run_add,(show Contact (run x (beginAt n)) from g.contact n).loss,missing]
  simp

theorem Ready.spatial (g : Ready x 0) (n : Nat) (r : Fin 4) (t : Nat) :
    detector.fires (experiment x n r t) ↔
      r=3 ∧ ∃k,t=beginAt n+(stride*k+197544) := by
  by_cases e : t<beginAt n
  · rw [experiment,if_pos e]
    exact iff_of_false (g.live (by decide) _).2 (by rintro ⟨_,k,a⟩;omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [experiment,if_neg e,Nat.add_sub_cancel_left,(show Contact (run x (beginAt n)) from g.contact n).spatial,dates,
    (show ∀j : Fin 4,target j=1 ↔ j=3 by decide +kernel) r]
  simp

theorem Ready.vertical (g : Ready x 0) (n : Nat) (r : Fin 4) (t : Nat) :
    Skein.vertical (experiment x n r) t ↔
      r=3 ∧ ∃k,t=beginAt n+(stride*k+197544) := by
  by_cases e : t<beginAt n
  · apply iff_of_false _ (by rintro ⟨_,k,a⟩;omega)
    intro h
    apply (g.live (by decide) t).1
    intro u l
    have z : experiment x n r (t+u) sensor=run x (t+u) sensor :=
      Decidable.byContradiction fun a => by
        obtain ⟨_,k,b⟩ := (g.failures n r (t+u)).mp a
        omega
    exact z.symm.trans (h u l)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  have a : Skein.vertical (experiment x n r) (beginAt n+s) ↔
      found (board (target r)) s := by
    unfold Skein.vertical found
    have z (u : Nat) : experiment x n r (beginAt n+s+u) sensor=
        run (board (target r)) (s+u) sensor := by
      rw [experiment,if_neg (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,
        (show Contact (run x (beginAt n)) from g.contact n).column]
    simp only [z]
  rw [a,((starts _).alarm _).1,dates,
    (show ∀j : Fin 4,target j=1 ↔ j=3 by decide +kernel) r]
  simp

end Rule30.ForwardLoom.Skein
