import Rule30.BobbinLogicBranchDiff

/-! A central series for the action on finite phase histories. Each
refinement compares one further finite difference of the final shift. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act shift)
set_option Elab.async false

abbrev Rel := Tape → Tape → Prop

def Same (n : Nat) (u v : Tape) := ∀s : Tape,s.length=n → act u s=act v s

structure Valid (n : Nat) (R : Rel) : Prop where
  extendsSame : ∀{u v},Same n u v → R u v
  sym : ∀{u v},R u v → R v u
  trans : ∀{u v w},R u v → R v w → R u w
  both : ∀{u v x y},R u v → R x y → R (u++x) (v++y)

def Central (R S : Rel) := ∀{u v},R u v → ∀w,S (u++w++v) (v++w++u)

variable {n k : Nat} {R S : Rel} {a b c d : Tape}

theorem Same.drop (h : Same (n+1) a b) : Same n a b := by
  intro s l
  have g := h (s++[0]) (by simp [l])
  rw [Action.last,Action.last] at g
  exact List.append_inj_left g ((Action.length ..).trans (Action.length ..).symm)

theorem Valid.raise (h : Valid n R) : Valid (n+1) R :=
  ⟨fun g => h.extendsSame g.drop,h.sym,h.trans,h.both⟩

theorem sameValid (n : Nat) : Valid n (Same n) where
  extendsSame x := x
  sym h s l := (h s l).symm
  trans h e s l := (h s l).trans (e s l)
  both h e s l := by
    rw [Action.append,Action.append,h s l,e _ ((Action.length ..).trans l)]

def gain (a b : Tape) : Field := fun s => shift a s - shift b s

def Level (n k : Nat) (a b : Tape) := Same n a b ∧ Small n k (gain a b)

theorem start (n : Nat) : Level n (5^n)=Same n := by
  funext u v
  exact propext ⟨fun h=>h.1,fun h=>⟨h,finite ..⟩⟩

theorem finish (n : Nat) : Level n 0=Same (n+1) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨p,e⟩ s l
    obtain ⟨t,i,rfl,r⟩ := Action.split l
    have g : shift u t=shift v t := (show ∀a b : Digit,a-b=0 → a=b by decide) _ _ (e t r)
    rw [Action.last,Action.last,p t r,g]
  · intro h
    refine ⟨h.drop,?_⟩
    intro s l
    have a := h (s++[0]) (by simp [l])
    rw [Action.last,Action.last,h.drop s l] at a
    have f := List.cons.inj (List.append_cancel_left a)
    exact (show ∀a b : Digit,0+a=0+b → a-b=0 by decide) _ _ f.1

theorem levelValid (n k : Nat) : Valid (n+1) (Level n k) where
  extendsSame {u v} h := by
    have z := h
    rw [←finish] at z
    exact ⟨z.1,(Small.zero n k).congr (fun _ l => (z.2 _ l).symm)⟩
  sym h := by
    refine ⟨(sameValid n).sym h.1,h.2.neg.congr ?_⟩
    exact fun _ _ => (show ∀a b : Digit,0-(a-b)=b-a by decide) _ _
  trans h e := by
    refine ⟨(sameValid n).trans h.1 e.1,(h.2.add e.2).congr ?_⟩
    exact fun _ _ => (show ∀a b c : Digit,a-b+(b-c)=a-c by decide) _ _ _
  both {u v x y} h e := by
    refine ⟨(sameValid n).both h.1 e.1,(h.2.add (e.2.pre u)).congr ?_⟩
    intro s l
    simp only [gain,Action.shift.product,h.1 s l]
    exact (show ∀a b c d : Digit,a-b+(c-d)=a+c-(b+d) by decide) _ _ _ _

theorem central (n k : Nat) : Central (Level n (k+1)) (Level n k) := by
  intro a b h c
  refine ⟨?_,(h.2 (a++c)).neg.congr ?_⟩
  · intro s l
    simp only [Action.append,h.1 s l]
    exact (h.1 _ (by rw [Action.length,Action.length,l])).symm
  intro s l
  simp only [gain,diff,Action.shift.product,Action.append,h.1 s l]
  have eq (a b c d e : Digit) : 0-((d-e)-(a-b))=a+c+e-(b+c+d) := by
    rw [(show ∀a b c d : Digit,a+b-(c+d)=a-c+(b-d) by decide),
      (show ∀a b c : Digit,a+c-(b+c)=a-b by decide)]
    exact (show ∀a b c d : Digit,0-((c-d)-(a-b))=a-b+(d-c) by decide) _ _ _ _
  exact eq _ _ _ _ _

theorem series (n : Nat) (P : Rel → Prop) (base : P (fun _ _ => True))
    (lift : ∀R S, Valid n R → Valid n S → Central R S → P R → P S) : P (Same n) := by
  induction n with
  | zero =>
    have eq : Same 0=(fun _ _ => True) := by
      funext a b
      exact propext ⟨fun _ => trivial,fun _ s l => by rw [List.eq_nil_of_length_eq_zero l];rfl⟩
    rw [eq];exact base
  | succ n ih =>
    have h := ih (fun r s g f => lift r s g.raise f.raise)
    rw [←start] at h
    rw [←finish]
    have dec (k : Nat) (g : P (Level n k)) : P (Level n 0) := by
      induction k with
      | zero => exact g
      | succ k h => exact h (lift _ _ (levelValid n (k+1)) (levelValid n k) (central n k) g)
    exact dec _ h

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
