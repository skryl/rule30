import Rule30.PentaInputPause

/-! A local external latch at site 179. Its only inputs after
initialization are the latest value at this site and the next
wire bit. It keeps one pending bit and 24 bits of history. -/
namespace Rule30.Penta.Slant.Difference.Input.Listen
set_option Elab.async false

structure State where
  field : Row
  recent : Nat
  held : Bool

def advance (z : State) (b : Bool) : State :=
  let q := update z.recent (z.field 179)
  let enter := decide (q=signature)
  let pending := z.held || b
  ⟨fun i => if i=179 ∧ (enter && pending)=true then true else step z.field i,
    q,pending && !enter⟩

def state (a : Bits) : Nat → State
  | 0 => ⟨ground 0,0,false⟩
  | t+1 => advance (state a t) (a (t+1))

def field (a : Bits) : Film := fun t => (state a t).field

/-- The date and the following predicates are used by the proof only. -/
def sample (u : Nat) := 442*((u-1)/442+1)
def Earlier (a : Bits) (t : Nat) := ∀u,0<u → a u=true → t<sample u
def Seen (a : Bits) (t : Nat) := ∃u,0<u ∧ u≤t ∧ a u=true

variable {a : Bits} {t u : Nat}

theorem bounds (a : Bits) (t : Nat) : (state a t).recent<2^24 := by
  cases t
  · change 0 < 2^24; decide
  rw [state]
  exact Nat.mod_lt _ (by decide)

theorem away (a : Bits) (t : Nat) (i : Int) (e : i≠179) :
    field a (t+1) i=step (field a t) i := by
  simp [field,state,advance,e]

theorem pending (q : (state a t).held=true ↔ Seen a t) :
    ((state a t).held || a (t+1))=true ↔ Seen a (t+1) := by
  rw [Bool.or_eq_true,q]
  constructor
  · rintro (⟨u,p,l,h⟩|h)
    · exact ⟨u,p,by omega,h⟩
    exact ⟨_,by omega,Nat.le_refl _,h⟩
  rintro ⟨u,p,l,h⟩
  by_cases w : u=t+1
  · subst u;exact Or.inr h
  exact Or.inl ⟨u,p,by omega,h⟩

theorem prior (h : Earlier a t) :
    (state a t).field=ground t ∧ (state a t).recent=reference t ∧
    ((state a t).held=true ↔ Seen a t) := by
  induction t with
  | zero =>
    refine ⟨rfl,by change 0=reference 0; decide +kernel,?_⟩
    exact iff_of_false (by change ¬false=true;decide) (by rintro ⟨u,p,l,_⟩;omega)
  | succ t ih =>
    obtain ⟨x,y,z⟩ := ih (fun u p l => Nat.lt_trans (Nat.lt_succ_self t) (h u p l))
    have b := pending z
    have d : reference (t+1)=signature → ¬Seen a (t+1) := by
      rintro r ⟨u,p,l,k⟩
      have v := (stepRef t).2.mp r
      have w := h u p k
      unfold sample at w;omega
    simp only [state,advance,x,y,grounds,(stepRef t).1]
    by_cases g : reference (t+1)=signature
    · have v := d g
      have e := mt b.mp v
      have f := Bool.eq_false_iff.mpr e
      simp only [f,g,decide_true,Bool.not_true,Bool.and_false]
      simp [v]
    simp [g,b]

end Rule30.Penta.Slant.Difference.Input.Listen
