import Rule30.CoarseChain

/-!
A label collision that first differs at i forces total blindness
at i+1. The argument compares a translation with one derivative,
then propagates the resulting blindness across the block.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {g : Corner}
variable (r : Stable g m p d)
include r

theorem Stable.translate (a : d x=d y) (z : Tape) :
    d (fun i => x i ^^ z i)=d (fun i => y i ^^ z i) := by
  let move (u : Tape) (n i : Nat) := if i<n then u i ^^ z i else u i
  have h (n : Nat) : d (move x n)=d (move y n) := by
    induction n with
    | zero => simpa [move] using a
    | succ n ih =>
      have advance (u : Tape) : move u (n+1)=put (move u n) n (z n) := by
        funext i
        by_cases e : i=n
        · simp [e,move]
        rw [put_other e]
        simp [move,show i<n+1 ↔ i<n by omega]
      rw [advance,advance]
      cases z n with
      | false =>
        have no (u : Tape) : put u n false=u := by funext;simp [Controlled.put]
        rwa [no,no]
      | true => exact r.flip ih n
  have final (u : Tape) : d (move u m)=d (fun i => u i ^^ z i) :=
    r.loc fun i l => if_pos l
  exact (final _).symm.trans ((h m).trans (final _))

theorem Stable.transfer (a : d x=d y) (u : Tape) :
    d u=d (fun i => (x i ^^ y i) ^^ u i) := by
  have e := r.translate a (fun i => x i ^^ u i)
  have q : (fun i => y i ^^ (x i ^^ u i))=(fun i => (x i ^^ y i) ^^ u i) := by
    funext i
    rw [← Bool.xor_assoc,Bool.xor_comm (y i)]
  rw [q] at e
  simpa using e

theorem Stable.pure (a : d x=d y)
    (c : ∀l,(x l ^^ y l)=decide (l=i)) : Blind d i := by
  intro u
  have w : (fun l => (x l ^^ y l) ^^ u l)=put u i true := by
    funext l
    by_cases h : l=i
    · subst l
      simp [c]
    simp [c,h,Controlled.put]
  exact (congrArg d w.symm).trans (r.transfer a u).symm

theorem Stable.adjacent (a : d x=d y) (e : Agree i x y) (ne : x i≠y i) :
    Blind d (i+1) := by
  obtain ⟨f,_,rel,h⟩ := r.edge i
  have b := r.transfer ((rel x y).mpr a) x
  apply r.pure (a.symm.trans b)
  intro l
  rw [difference (h x y e ne)]
  exact (show ∀p q c : Bool, (q ^^ (((p ^^ q) ^^ c) ^^ p))=c by decide) _ _ _

theorem Stable.after (a : d x=d y) (j : Nat) (no : ¬Agree j x y) : Blind d j := by
  induction j with
  | zero => exact False.elim (no fun _ l => nomatch l)
  | succ j ih =>
    by_cases e : Agree j x y
    · apply r.adjacent a e
      intro eq
      apply no
      intro i hi
      by_cases h : i=j
      · rwa [h]
      exact e _ (by omega)
    exact r.adjacent (ih e x) (Controlled.put_before _ _ (by omega)) (by simp)

end Rule30.Coarse
