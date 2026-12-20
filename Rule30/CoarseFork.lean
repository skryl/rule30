import Rule30.CoarseDiagonal

/-!
After any number of ticks, one actual common prefix of exterior
observations has continuations giving all three different one-tick
actions. No assertion about following a prescribed prefix.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable (g : Corner)

theorem past (z : Tape) (n t : Nat) (h : 2*t≤n) :
    motion g (put z n true) t=motion g z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e (j : Nat) (l : j≤1) : field g (put z n true) t j=field g z t j :=
      cone g t j fun k _ r => put_other (by omega) _ _
    simp only [motion,ih (by omega),key,e 0 (by omega),e 1 (by omega)]

theorem fork (t : Nat) :
    ∃z,∀s,∃w,motion g w t=motion g z t ∧ act g (key g w t)=act g s := by
  obtain ⟨z,h⟩ := assign g (fun i => (2*t-i)/2) (fun _ => g.u) 0 (2*t+1)
  have d : field g z t 0=g.u := by
    simpa only [show (2*t-0)/2=t by omega] using h 0 (by omega) (by omega)
  have a (i : Nat) (l : i≤1) :
      field g (put z (i+2*t) true) t i= !field g z t i := by
    apply fast
    intro r lt
    simpa only [show (2*t-(i+2*(t-r)-1))/2=r by omega]
      using h (i+2*(t-r)-1) (by omega) (by omega)
  have b : field g (put z (1+2*t) true) t 0=g.u :=
    (cone g t 0 (y:=z) (fun k _ r => put_other (by omega) _ _)).trans d
  have opp {p q : Bool} (ne : p≠q) : (!p)=q := by
    cases p <;> cases q <;> first | rfl | contradiction
  refine ⟨z,?_⟩
  rintro ⟨p,q⟩
  by_cases e : p=g.u
  · subst p
    by_cases f : field g z t 1=q
    · exact ⟨z,rfl,by rw [key,d,f]⟩
    exact ⟨_,past g z (1+2*t) t (by omega),by rw [key,b,a 1 (by omega),opp f]⟩
  refine ⟨_,past g z (0+2*t) t (by omega),?_⟩
  rw [key,a 0 (by omega),d,opp (Ne.symm e)]
  funext x j
  match j with
  | 0 => simp [act,drive,gate,beq_eq_false_iff_ne.mpr e]
  | 1 => rfl
  | _+2 => rfl

end Rule30.Coarse
