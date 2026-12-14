import Rule30.TransitGateCodes

/-!
Adding independent admissible toggles to all output cells keeps
the action signature intact. Each such mask has a unique binary
code through every requested width.
-/
namespace Rule30.Controlled.Exact.Codes
open Arithmetic

def offset : Nat → Nat
  | 0 => 0
  | n+1 => offset n + width n

def row (a : Tape) (i : Nat) := decode i (shift (offset i) a)

theorem row_ok (a : Tape) (i : Nat) : Admissible i (row a i) :=
  legal i _

theorem row_same {m : Nat} {a b : Tape} :
    (∀ i, i < m → row a i = row b i) ↔ Agree (offset m) a b := by
  induction m with
  | zero => exact ⟨fun _ _ h => by simp [offset] at h,fun _ _ h => by omega⟩
  | succ m ih =>
    rw [offset,split,← ih,← unique]
    constructor
    · intro h
      exact ⟨fun _ hi => h _ (by omega),h m (by omega)⟩
    rintro ⟨lo,top⟩ i lt
    by_cases eq : i=m
    · subst i
      exact top
    exact lo i (by omega)

theorem row_all (m : Nat) (f : Nat → Test) (ok : ∀ i, i < m → Admissible i (f i)) :
    ∃ a, ∀ i, i < m → row a i = f i := by
  induction m with
  | zero => exact ⟨fun _ => false,fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨a,e⟩ := ih (fun i lt => ok i (by omega))
    obtain ⟨b,p⟩ := onto (ok m (by omega))
    let z := join (offset m) a b
    have l : ∀ i, i < m → row z i = row a i := row_same.mpr (head _ _ _)
    refine ⟨z,fun i hi => ?_⟩
    by_cases h : i=m
    · subst i
      unfold row z
      rw [tail,p]
    exact (l _ (by omega)).trans (e _ (by omega))

theorem vanished (i r : Nat) (f : Test) (h : Admissible (i+2*r) f) :
    chain i r f = fun _ => false := by
  induction r generalizing f with
  | zero => exact delta_zero h.small
  | succ r ih =>
    rw [show i+2*(r+1)=i+2*r+2 by omega] at h
    rw [chain,ih _ h.2]

def mask (u : Transform) (a : Tape) : Transform := fun x i => u x i ^^ row a i x

theorem mask_tri {u : Transform} (h : Unitriangular u) (a : Tape) :
    Unitriangular (mask u a) := by
  intro x y i e
  rw [mask,mask,(row_ok a i).small _ _ e,← h x y i e]
  exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) by decide) _ _ _

theorem mask_signature {m L : Nat} {u : Transform} (h : Signature m L u) (a : Tape) :
    Signature m L (mask u a) := by
  intro i r lt x
  have eq : column (mask u a) (i+2*r) = plus (column u (i+2*r)) (row a (i+2*r)) := by
    funext y
    exact (show ∀ a b : Bool, (!(a ^^ b)) = (!a ^^ b) by decide) _ _
  rw [eq,chain_plus,vanished i r _ (row_ok _ _),plus,h i r lt,Bool.xor_false]

theorem mask_same {m : Nat} (u : Transform) {a b : Tape} :
    (∀ x, Agree m (mask u a x) (mask u b x)) ↔ Agree (offset m) a b := by
  rw [← row_same]
  constructor
  · intro e i lt
    funext x
    exact (show ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b=c by decide) _ _ _ (e x i lt)
  intro e x i lt
  rw [mask,mask,e i lt]

theorem mask_all {m L : Nat} {u v : Transform}
    (a : Unitriangular u) (b : Unitriangular v)
    (p : Signature m L u) (q : Signature m L v) :
    ∃ c, ∀ x, Agree m (mask u c x) (v x) := by
  obtain ⟨c,d⟩ := row_all m (fun i => plus (column v i) (column u i))
    (fun _ lt => compare_legal b a q p lt)
  refine ⟨c,fun x i lt => ?_⟩
  rw [mask,d i lt,plus,column,column]
  exact (show ∀ a b : Bool, (a ^^ (!b ^^ !a)) = b by decide) _ _

end Rule30.Controlled.Exact.Codes
