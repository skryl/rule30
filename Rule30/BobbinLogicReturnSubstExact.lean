import Rule30.BobbinLogicReturnSubstUniform

/-! An exact decoder on binary words cannot undo a strictly expanding
substitution with determinant prime to five. There is no condition on
its exit phases. The two underlying blocks need only be noncommuting. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
open Action (act below)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {a b p q s t : Tape} {u v : Word} {i : Bool}

theorem Decoder.distributes (h : Separates u v) (e : Decoder s a b u v)
    (j : Reach a b u v s p) (w : Word) :
    below (expand a b w) p=expand (below a s) (below b s) w := by
  induction w generalizing p with
  | nil =>
    suffices below [] p=[] from this
    clear j
    induction p with
    | nil => rfl
    | cons i t ih => exact ih
  | cons i w ih =>
    rw [cons,below.product,uniform h e j (Reach.self _ _ _ _ _),ih ((Reach.letter h _ _ _ _ _).mpr j)]
    cases i <;> rfl

theorem Decoder.images (h : Separates u v) (e : Decoder s a b u v) :
    expand (below a s) (below b s) u=a ∧ expand (below a s) (below b s) v=b := by
  have g (i : Bool) := (e.distributes h (Reach.self _ _ _ _ _) (replace u v [i])).symm.trans (e [i])
  have d (i : Bool) : expand a b [i]=letter a b i := by
    rw [cons,show expand a b []=[] from rfl,List.append_nil]
  have q := g false
  have r := g true
  rw [replace.one,d] at q r
  exact ⟨q,r⟩

theorem Decoder.descend (h : Separates u v) (e : Decoder s a b u v) :
    Decoder s (below a s) (below b s) u v := by
  obtain ⟨j,k⟩ := e.images h
  have r (w : Word) : expand (below a s) (below b s) (replace u v w)=expand a b w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [show i::w=[i]++w from rfl,replace.append,replace.one,append,ih]
      change _=expand a b (i::w)
      cases i
      · rw [show (if false then v else u)=u from rfl,j];rfl
      rw [show (if true then v else u)=v from rfl,k];rfl
  intro w
  rw [r]
  exact e.distributes h (Reach.self _ _ _ _ _) w

/-- Exit phases may depend on the input word. -/
theorem irreversible (h : Separates u v) (l : 2<u.length+v.length)
    (z : a ++ b≠b ++ a) : ¬Decoder s a b u v := by
  intro e
  generalize k : a.length+b.length=n
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    obtain ⟨q,r⟩ := e.images h
    have j : below a s ++ below b s≠below b s ++ below a s := by
      intro c
      have p := commute c u v
      rw [q,r] at p
      exact z p
    have d := larger h l j
    rw [q,r] at d
    exact ih _ (Nat.lt_of_lt_of_eq d k) j (e.descend h) rfl

/-- Uniform exact inversion requires count determinant divisible by
five, even when the exiting hidden histories are completely free. -/
theorem determinant (e : Decoder s a b u v) (z : a ++ b≠b ++ a)
    (l : 2<u.length+v.length) :
    phase (u.count false)*phase (v.count true)=phase (u.count true)*phase (v.count false) := by
  apply Classical.byContradiction
  intro ne
  exact irreversible (Independent.separates ne) l z e

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
