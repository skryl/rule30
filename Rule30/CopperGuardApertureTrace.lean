import Rule30.CopperGuardApertureMask

/-! A legal fourteen-visit trajectory passes every finite filter.
This holds for any changing eastern continuation. -/
namespace Rule30.Copper.GuardAperture
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1000000

abbrev Tape := Nat → Nat → Nat

structure Legal (p : Tape) : Prop where
  zero : ∀t,p t 0=0
  extend : ∀t n,p t (n+1)=p t n ∨ p t (n+1)=p t n+2^n
  fixed : ∀t,t<144 → ∀n,n<8 → t%11=0 → p t (n+1)=8%2^(n+1)
  step : ∀t,t+1<144 → ∀n,
    (swept n t (p t (n+1))).testBit (p (t+1) (n+1)%8191)=true

def Admits (p : Tape) (n : Nat) : Nat → Chart → Prop
  | _,[] => True
  | t,r::rs => t<144 ∧ Fits (p t n) r ∧ Admits p n (t+1) rs

variable {p : Tape} {c : Chart} {t n : Nat} {l : Region}

theorem Legal.first (h : Legal p) (d : Nat) (u : t+d≤144) :
    Admits p 0 t (List.replicate d (some [0])) := by
  induction d generalizing t with
  | zero => trivial
  | succ d ih =>
    rw [List.replicate_succ,Admits]
    exact ⟨by omega,by rw [h.zero];exact List.mem_cons_self,(ih (by omega))⟩

theorem Legal.forward (h : Legal p) (r : t<144) (g : Fits (p t (n+1)) l)
    (v : Admits p n (t+1) c) : Admits p (n+1) t (grow n t l c) := by
  induction c generalizing t l with
  | nil => exact ⟨r,g,trivial⟩
  | cons q c ih =>
    obtain ⟨u,w,z⟩ := v
    have m := widen w (h.extend _ n) (h.fixed _ u n)
    exact ⟨r,g,ih u (leftSafe g m (h.step _ u _)) z⟩

theorem Legal.backward (h : Legal p) (v : Admits p (n+1) t c) :
    Admits p (n+1) t (back n t c) := by
  induction c generalizing t with
  | nil => trivial
  | cons q c ih =>
    obtain ⟨u,w,z⟩ := v
    have m := ih z
    rw [back]
    cases d : back n (t+1) c with
    | nil => exact ⟨u,w,trivial⟩
    | cons y ys =>
      rw [d] at m
      exact ⟨u,rightSafe w m.2.1 (h.step _ m.1 _),m⟩

theorem Admits.trimmed (v : Admits p n t c) : Admits p n t (c.map trim) := by
  induction c generalizing t with
  | nil => trivial
  | cons q c ih => exact ⟨v.1,forget v.2.1,ih v.2.2⟩

theorem Legal.layers (h : Legal p) (v : Admits p n 0 c) :
    Admits p (n+1) 0 (layer n c) := by
  cases c with
  | nil => trivial
  | cons q c =>
    obtain ⟨u,w,z⟩ := v
    exact (h.backward (h.forward u (widen w (h.extend _ n) (h.fixed _ u n)) z)).trimmed

theorem Legal.accepted (h : Legal p) (n : Nat) : Admits p n 0 (strip n) := by
  induction n with
  | zero => exact h.first _ (by decide)
  | succ n ih => exact h.layers ih

theorem Admits.possible (v : Admits p n t c) : empty c=false := by
  induction c generalizing t with
  | nil => rfl
  | cons q c ih =>
    obtain ⟨_,w,z⟩ := v
    have f : q≠some [] := by
      intro e
      rw [e,Fits] at w
      cases w
    rw [empty,List.any_cons,beq_eq_false_iff_ne.mpr f,Bool.false_or]
    exact ih z

end Rule30.Copper.GuardAperture
