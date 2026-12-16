import Rule30.FlareForestPass

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

/-- The phase of every freshly appended block begins at e modulo
the program size. A phase survives if one of its high children does. -/
def roll (p : Program) (e : Nat) (f : Mask p) : Mask p :=
  fun i => sees p e f (p.rules i)
def layer (p : Program) (e : Nat) : Nat → Mask p
  | 0 => fun _ => true
  | n+1 => roll p e (layer p e n)
def lasting (p : Program) (e : Nat) := layer p e p.size

variable {p : Program} {a b e n : Nat} {f g : Mask p} {w : Word}

theorem samePhase (h : a%p.size=b%p.size) (f : Mask p) (w : Word) :
    sees p a f w=sees p b f w := by
  induction w generalizing a b with
  | nil => rfl
  | cons x w ih =>
    have q : phase p a=phase p b := Fin.ext h
    rw [sees,sees,q,ih (b:=b+1) (by rw [←Nat.mod_add_mod a,h,Nat.mod_add_mod])]

theorem splitWord (p : Program) (a : Nat) (f : Mask p) (v w : Word) :
    sees p a f (v++w)=(sees p a f v || sees p (a+v.length) f w) := by
  induction v generalizing a with
  | nil => simp [sees]
  | cons x v ih =>
    rw [List.cons_append,sees,ih,sees,List.length_cons,Bool.or_assoc,
      show a+1+v.length=a+(v.length+1) by omega]

theorem across (l : Aligned p) (a e : Nat) (f : Mask p) (w : Word) :
    sees p e f (emit p a w)=sees p a (roll p e f) w := by
  induction w generalizing a with
  | nil => rfl
  | cons x w ih =>
    cases x
    · simp [sees,emit,ih]
    rw [emit,if_pos rfl,splitWord,samePhase (a:=e+_) (b:=e) (by rw [Nat.add_mod,l];simp),
      ih,sees,Bool.true_and,roll]

theorem inclusion (h : ∀ i,f i=true → g i=true) (a : Nat) (w : Word) :
    sees p a f w=true → sees p a g w=true := by
  induction w generalizing a with
  | nil => simp [sees]
  | cons x w ih =>
    simp only [sees,Bool.or_eq_true,Bool.and_eq_true]
    rintro (⟨b,c⟩|c)
    · exact .inl ⟨b,h _ c⟩
    exact .inr (ih _ c)

theorem decreasing (p : Program) (e n : Nat) :
    ∀ i,layer p e (n+1) i=true → layer p e n i=true := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro i
    rw [layer,layer]
    exact inclusion ih e (p.rules i)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
