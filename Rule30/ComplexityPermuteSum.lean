import Rule30.ComplexityPermuteData
import Rule30.ComplexityRouteList

/-! Total contributions of a permuted list of signed targets.
A single constant word cancels them, even when the two targets
coincide or one is absent. -/
namespace Rule30.Complexity.Uniform.Route.Permute
open Actions (Cell)
set_option maxHeartbeats 4500000
set_option Elab.async false

variable {n : Nat}
abbrev End (n : Nat) := Option (Fin n)
def hit (p : End n) (x : Fin n) : Bool := decide (some x=p)
def Bij (r : Fin n → Fin n) : Prop := ∀z,∃y,∀x,r x=z ↔ x=y

theorem compose {l r : Fin n → Fin n} (hl : Bij l) (hr : Bij r) : Bij (r ∘ l) := by
  intro z
  obtain ⟨u,hu⟩ := hr z
  obtain ⟨v,hv⟩ := hl u
  exact ⟨v,fun x => (hu (l x)).trans (hv x)⟩

variable (m : Mode) (h : Hue)

def sum (f : Fin n → Bool) : List (Fin n) → Cell → Cell
  | [],i => i
  | y::ys,i => sum f ys (turn m h (f y) i)

theorem slide (f : Fin n → Bool) (ys : List (Fin n)) (k : Hue) (b : Bool) (i : Cell) :
    sum m h f ys (turn m k b i)=turn m k b (sum m h f ys i) := by
  induction ys generalizing i with
  | nil => rfl
  | cons y ys ih => rw [sum,sum,swap m h k,ih]

theorem unique (p : End n) (ys : List (Fin n)) (nd : ys.Nodup) (i : Cell) :
    sum m h (hit p) ys i=turn m h (decide (∃y∈ys,some y=p)) i := by
  induction ys generalizing i with
  | nil => simp [sum,turn]
  | cons y ys ih =>
    rw [List.nodup_cons] at nd
    rw [sum,ih nd.2]
    by_cases e : some y=p
    · subst p
      simp [hit,nd.1,turn]
    · have eq : (∃a∈y::ys,some a=p) ↔ (∃a∈ys,some a=p) := by
        simp [List.mem_cons,or_and_right,exists_or,e]
      simp only [eq,hit,decide_eq_false e]
      rfl

theorem total (r : Fin n → Fin n) (b : Bij r) (p : End n) (i : Cell) :
    sum m h (hit p ∘ r) (List.finRange n) i=turn m h p.isSome i := by
  suffices ∃q : End n, hit p ∘ r=hit q ∧ q.isSome=p.isSome by
    obtain ⟨q,e,l⟩ := this
    rw [e,unique _ _ _ _ (nodup n),←l]
    cases q with
    | none => simp
    | some z => simp [member z]
  cases p with
  | none =>
    refine ⟨none,?_,rfl⟩
    funext x
    simp [hit]
  | some z =>
    obtain ⟨y,hy⟩ := b z
    refine ⟨some y,?_,rfl⟩
    funext x
    simp [hit,hy]

variable (r : Fin n → Fin n) (p q : End n)

def effect (z : Fin n) := pair m h (hit p z) (hit q z)

def sweep (ys : List (Fin n)) (i : Cell) :=
  sum m h (hit p ∘ r) ys (sum m (back m h) (hit q ∘ r) ys i)

theorem start (y : Fin n) (ys : List (Fin n)) (i : Cell) :
    sweep m h r p q (y::ys) i=sweep m h r p q ys (effect m h p q (r y) i) := by
  simp only [sweep,sum,Function.comp_apply,effect,pair,slide]

theorem move (ys : List (Fin n)) (k : Hue) (z : Fin n) (i : Cell) :
    sweep m h r p q ys (effect m k p q z i)=effect m k p q z (sweep m h r p q ys i) := by
  simp only [sweep,effect,pair,slide]

theorem exchange (k : Hue) (x y : Fin n) (i : Cell) :
    effect m h p q x (effect m k p q y i)=effect m k p q y (effect m h p q x i) := by
  unfold effect pair
  rw [swap m (back m h) k,swap m (back m h) (back m k),
    swap m h k,swap m h (back m k)]

theorem remove (b : Bij r) (i : Cell) :
    pair m h q.isSome p.isSome (sweep m h r p q (List.finRange n) i)=i := by
  rw [sweep,total _ _ _ b,total _ _ _ b]
  unfold pair
  rw [undo,swap,undo]

end Rule30.Complexity.Uniform.Route.Permute
