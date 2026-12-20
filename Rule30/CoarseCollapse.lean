import Rule30.CoarseKernel

/-! The western bit is blind as soon as the decoder is not
injective. A collision reaching bit zero then loses everything. -/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {g : Corner}

theorem Stable.west (r : Stable g (m+1) p d) (a : d x=d y)
    (ne : ¬Agree (m+1) x y) : Blind d m := by
  by_cases h : Agree m x y
  · have diff : x m≠y m := by
      intro e
      apply ne
      intro i l
      by_cases q : i=m
      · rwa [q]
      exact h i (by omega)
    have b : d (put x m true)=d y := by
      apply r.loc
      intro i l
      by_cases q : i=m
      · subst i
        simp [negated diff]
      rw [put_other q]
      exact h i (by omega)
    apply r.pure (b.trans a.symm)
    intro l
    by_cases q : l=m <;> simp [Controlled.put,q]
  exact r.after a m h

theorem Stable.collapse (r : Stable g m p d) (a : d x=d y) (ne : x 0≠y 0) :
    ∀u v,d u=d v := by
  have tail (u v : Tape) (e : u 0=v 0) : d u=d v := by
    let join (n i : Nat) := if i<n then v i else u i
    have h (n : Nat) : d (join n)=d u := by
      induction n with
      | zero => simp [join]
      | succ n ih =>
        have step : join (n+1)=put (join n) n (u n ^^ v n) := by
          funext i
          by_cases q : i=n
          · simp [join,q]
          rw [put_other q]
          simp [join,show i<n+1 ↔ i<n by omega]
        rw [step]
        by_cases q : u n=v n
        · have w : put (join n) n (u n ^^ v n)=join n := by
            funext i
            simp [Controlled.put,q]
          rwa [w]
        have pos : 0<n := Nat.pos_of_ne_zero (by intro z;subst n;contradiction)
        have t := r.after a n (fun b => ne (b 0 pos))
        rw [show (u n ^^ v n)=true by simpa using q]
        exact (t _).trans ih
    exact (h m).symm.trans (r.loc fun i l => if_pos l)
  intro u v
  by_cases e : u 0=v 0
  · exact tail u v e
  apply (r.transfer a u).trans
  apply tail
  simp [negated ne,negated e]

end Rule30.Coarse
