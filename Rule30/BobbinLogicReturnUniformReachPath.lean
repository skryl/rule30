import Rule30.BobbinLogicReturnUniformReachLift
import Rule30.BobbinLogicReturnUniformPilot

/-!
Between two active digits, one child of each controller suffices.
Energy normalization provides a route to the next productive digit.
At an imposed entry phase, at most one phase choice can spoil a route.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
open Action (below)
open Energy (mass)
open Branch (sec jump)
set_option Elab.async false

variable {k : Nat} {p : Digit} {l w : Tape}

theorem previous {t : Tape} (a : 0<mass (below w t)) : 0<mass w := by
  cases t with
  | nil => exact a
  | cons i t =>
    apply Nat.pos_of_ne_zero
    intro z
    have e : sec w i=[] := List.eq_nil_of_length_eq_zero ((Energy.mass.length ..).trans z)
    change 0<mass (below (sec w i) t) at a
    rw [e,blank] at a
    exact Nat.lt_irrefl 0 a

theorem path (f : Strong k) (l w s : Tape) (a : 0<mass (below w s))
    (d : jump (below w s)≠0) : ∃ p, Free k p l w := by
  induction s generalizing w l with
  | nil => exact ⟨0,(f _ _ _ a d 0 0).free⟩
  | cons i s ih =>
    by_cases z : jump w=0
    · let p := i-jump l
      have e : phaseAt p l=i := (show ∀ i d : Digit,i-d+d=i by decide) _ _
      obtain ⟨q,g⟩ := ih (sec l p) (sec w i) a d
      refine ⟨p,(back z (q-i) 0 ?_).free⟩
      rw [e,show ∀i q : Digit,i+(q-i)=q by decide]
      exact g
    exact ⟨0,(f _ _ _ (previous a) z 0 0).free⟩

theorem somewhere (f : Strong k) (l w : Tape) (a : 0<mass w) :
    ∃ p, Free k p l w := by
  obtain ⟨s,_,h⟩ := Energy.normalize w _ a (Energy.bound _)
  have e : below w (s++[0]) = [2,3] := by rw [Action.below.append,h];rfl
  exact path f l w (s++[0]) (by rw [e];decide) (by rw [e];decide)

theorem safe (f : Strong k) (a : 0<mass w) (t : 0<mass (sec w (phaseAt p l))) :
    Free k p l w := by
  by_cases z : jump w=0
  · obtain ⟨q,h⟩ := somewhere f (sec l p) (sec w (phaseAt p l)) t
    apply (back z (q-phaseAt p l) 0 ?_).free
    rw [show ∀i q : Digit,i+(q-i)=q by decide]
    exact h
  exact (f _ _ _ a z 0 0).free

theorem avoid (a : 0<mass w) (i j : Digit) :
    ∃ b, ∀ d : Digit, d≠b → 0<mass (sec w (i+d+j)) := by
  have ne : sec w 0 ≠ [] := List.ne_nil_of_length_pos (by rw [Energy.mass.length];exact a)
  obtain ⟨r,v,e⟩ := List.exists_cons_of_ne_nil ne
  refine ⟨3-r-j-i,fun d h => ?_⟩
  have t : 0<(put 0 (i+d+j+r)).length :=
    (show ∀ i j r d : Digit,d≠3-r-j-i → 0<(put 0 (i+d+j+r)).length by decide) i j r d h
  rw [Normal.uniform,e,Normal.move,List.map_cons,Energy.mass]
  omega

/-- Every incoming phase is permitted. Once a live first row is
known, all but at most one choice of root shift admit any mass. -/
theorem room (f : Strong k) (a : 0<mass w) (t : 0<mass (sec w (phaseAt p l))) :
    ∃ b, ∀ d, d≠b → ∀ m, Fixed k p l w d m := by
  obtain ⟨b,g⟩ := avoid t (phaseAt p l) (jump (sec l p))
  refine ⟨b,fun d e m => ?_⟩
  by_cases z : jump w=0
  · exact back z d m (safe f t (g d e))
  exact f _ _ _ a z d m

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
