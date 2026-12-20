import Rule30.LampStopBorrowDrumEntry

/-!
Prefix exclusion for ten-digit blocks. The first eight readings on
a staggered ray can be completely arbitrary. Every potential match
beginning there would have to extend into the first six block digits.
-/
namespace Rule30.LampStop.Borrow.Drum
open Diagonal (Digit)
open Diagonal.Packets (readAt)

structure Block (u : List Digit) : Prop where
  size : u.length=10
  short : ∀p : Fin 3,score cap p u≤cap p
  full : ∀i : Fin 10,score cap 0 (u.drop i.val)≤13
  first : ∀d : Fin 8, ∃i : Fin 6, u[i.val]? ≠ some (target (8-d.val+i.val))

variable {x : Row} {j : Int} {T M : Nat} {u v : List Digit}

private theorem extend_bound (h : Clean v) (p : Fin 3) (w : List Digit) :
    span p (w++v)≤score cap p w := by
  induction w generalizing p with
  | nil => exact h.short p
  | cons d w ih =>
    unfold span at *
    rw [List.cons_append,score,score]
    by_cases b : d=target p.val
    · rw [if_pos b,if_pos b];exact Nat.add_le_add_right (ih _) _
    rw [if_neg b,if_neg b];omega

theorem Block.clean (b : Block u) (c : Clean v) : Clean (u++v) := by
  refine ⟨fun p => Nat.le_trans (extend_bound c p u) (b.short p),?_⟩
  intro i
  by_cases f : i<u.length
  · rw [List.drop_append_of_le_length (by omega)]
    exact Nat.le_trans (extend_bound c 0 _) (b.full ⟨i,by rw [←b.size];exact f⟩)
  rw [show i=u.length+(i-u.length) by omega,List.drop_append]
  exact c.full (i-u.length)

def Safe (x : Row) (j : Int) (T M : Nat) :=
  ∃ u, Reads x (j-1) (T+8) u ∧ Clean u ∧ M+14≤T+8+u.length ∧
    (∀t,t<8 → ¬tagged x j (T+t))

theorem block_safe (b : Block u) (a : Reads x (j-1) (T+8) u)
    (c : Clean v) (d : Reads x (j-1) (T+10+8) v)
    (l : M+14≤T+10+8+v.length) : Safe x j T M := by
  refine ⟨u++v,?_,b.clean c,by rw [List.length_append,b.size];omega,?_⟩
  · intro i h
    by_cases k : i<u.length
    · rw [List.getElem_append_left k,a _ k]
    rw [List.getElem_append_right (by omega)]
    have r : i-u.length<v.length := by rw [List.length_append] at h;omega
    rw [show T+8+i=T+10+8+(i-u.length) by rw [b.size] at k ⊢;omega,d _ r]
  · intro t h tag
    obtain ⟨i,e⟩ := b.first ⟨t,h⟩
    have p := (tag_iff _ _ _).mp tag (8-t+i.val) (by omega)
    have f : i.val<u.length := by rw [b.size];omega
    rw [show T+t+(8-t+i.val)=T+8+i.val by omega,a _ f] at p
    exact e ((List.getElem?_eq_getElem f).trans (congrArg some p))

theorem Safe.silent (h : Safe x j 0 M) (t : Nat) (l : t<M) : ¬tagged x j t := by
  obtain ⟨u,a,c,n,r⟩ := h
  by_cases k : t<8
  · simpa using r t k
  have q : Reads (run x 8) (j-8-1) 0 u := by
    intro i e
    rw [Nat.zero_add,show j-8-1=j-1-↑(8:Nat) by omega,later]
    exact a i e
  intro v
  apply no_tag q c (t-8) (by omega)
  rw [tag_iff]
  intro i f
  rw [show j-8-1=j-1-↑(8:Nat) by omega,later,show 8+(t-8+i)=t+i by omega]
  exact (tag_iff _ _ _).mp v i f

end Rule30.LampStop.Borrow.Drum
