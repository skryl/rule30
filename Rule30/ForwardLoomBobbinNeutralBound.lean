import Rule30.ForwardLoomBobbinNeutral

/-! A restoring region cannot shift the cursor fewer than five times
unless it never shifts it. In the absence of shifts, individual high
lineages evolve independently, even when they split into two. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Neutral
open Action (act below)
set_option Elab.async false

theorem drift (p : Digit) (w : Tape) : (send p w).write=p+phase (w.count 3) := by
  induction w generalizing p with
  | nil => exact (show ∀p : Digit,p=p+phase 0 by decide) p
  | cons r w ih =>
    rw [send.cons,pre]
    change (send (next p r) w).write=_
    rw [ih,next]
    by_cases e : r=3
    · rw [e,List.count_cons_self,phase.add,if_pos rfl]
      exact (show ∀p q : Digit,p+1+q=p+(q+1) by decide) _ _
    rw [List.count_cons_of_ne e,if_neg e]

variable {p : Digit} {w s : Tape}

theorem Quiet.none (h : Quiet (p::s) w) : 3 ∉ w := by
  have g := h.1
  have f := h.2.1
  rw [drift] at g
  have k : phase (w.count 3)=0 :=
    (show ∀x y : Digit,x+y=x → y=0 by decide) _ _ g
  apply List.count_eq_zero.mp
  have z : w.count 3%5=0 := congrArg Fin.val k
  omega

theorem split (p : Digit) (h : 3 ∉ w) :
    (send p w).ones=w.flatMap (put p) := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    have u : r≠3 := fun e=>h (by rw [e];simp)
    have v : 3 ∉ w := fun e=>h (List.mem_cons_of_mem _ e)
    rw [send.cons,pre,List.flatMap_cons,next,if_neg u]
    exact congrArg (List.append _) (ih v)

theorem Quiet.lineage (h : Quiet s w) : ∀r∈w,safe r s=true := by
  induction s generalizing w with
  | nil => intro r _;rfl
  | cons p s ih =>
    intro r hr
    have x := h.none
    have y := ih h.2.2
    rw [split _ x] at y
    rw [safe,Bool.and_eq_true,bne_iff_ne,List.all_eq_true]
    exact ⟨fun e=>x (e ▸ hr),fun u hu=>y u (List.mem_flatMap.mpr ⟨r,hr,hu⟩)⟩

theorem mono (h : Quiet (p::s) w) (e : thin (p::s)=true) :
    ∃d : Digit,d.val<3 ∧ w=List.replicate w.length d := by
  let d : Digit := if safe 0 (p::s) then 0 else if safe 1 (p::s) then 1 else 2
  refine ⟨d,by unfold d; split <;> first | decide | split <;> decide,?_⟩
  apply List.eq_replicate_of_mem
  intro r hr
  have v := h.lineage r hr
  have cases5 : ∀j : Digit,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
  have g := h.none
  unfold thin at e
  unfold d
  rcases cases5 r with rfl|rfl|rfl|rfl|rfl
  · rw [if_pos v]
  · rw [v] at e
    cases t : safe 0 (p::s) <;> simp [v,t] at e ⊢
  · rw [v] at e
    cases t : safe 0 (p::s) <;> cases z : safe 1 (p::s) <;> simp [t,z] at e ⊢
  · exact (g hr).elim
  · simp [v] at e

theorem unitLength (p d : Digit) (k : Nat) (h : d.val<3) :
    (send p (List.replicate k d)).ones.length=k := by
  have z : ∀q r : Digit,r.val<3 → next q r=q ∧ (put q r).length=1 := by decide
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,send.cons,(z p d h).1,pre]
    change (put p d ++ (send p (List.replicate k d)).ones).length=_
    rw [List.length_append,(z p d h).2,ih,Nat.add_comm]

theorem absent (h : Quiet (p::s) w) (e : dead (p::s)=true) : w=[] := by
  cases w with
  | nil => rfl
  | cons r w =>
    have g := h.lineage r (List.mem_cons_self ..)
    have cases5 : ∀j : Digit,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
    rcases cases5 r with rfl|rfl|rfl|rfl|rfl <;> first
      | exact (h.none (List.mem_cons_self ..)).elim
      | simp [dead,g] at e

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Neutral
