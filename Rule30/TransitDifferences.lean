import Rule30.Arithmetic

/-!
Finite differences along appending a control pair. On a triangular
list of Boolean coordinates, every function depending on the list is
annihilated by any sufficiently long sequence of these differences.
-/
namespace Rule30.Transit
open Arithmetic

abbrev Word := List Signal
abbrev Test := Word → Bool

def Same (L : List Test) (u v : Word) : Prop := ∀ c, c ∈ L → c u = c v

def Uses (L : List Test) (f : Test) : Prop := ∀ u v, Same L u v → f u = f v

def diff (s : Signal) (f : Test) : Test := fun w => f w ^^ f (w ++ [s])

def differences : Word → Test → Test
  | [], f => f
  | s::z, f => diff s (differences z f)

def Tri : List Test → Prop
  | [] => True
  | c::l => Tri l ∧ ∀ s, Uses l (diff s c)

variable {L : List Test} {c f : Test} {u v : Word}

theorem Same.refl (L : List Test) (w : Word) : Same L w w := fun _ _ => rfl

theorem Same.symm (e : Same L u v) : Same L v u := fun _ ha => (e _ ha).symm

theorem Same.trans {w : Word} (e : Same L u v) (d : Same L v w) :
    Same L u w := fun _ ha => (e _ ha).trans (d _ ha)

theorem Same.cons (e : Same L u v) (d : c u = c v) : Same (c::L) u v := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | h
  · exact d
  · exact e _ h

theorem Same.tail (e : Same (c::L) u v) : Same L u v :=
  fun _ ha => e _ (List.mem_cons_of_mem _ ha)

theorem Tri.append (t : Tri L) (e : Same L u v) (s : Signal) :
    Same L (u++[s]) (v++[s]) := by
  induction L with
  | nil => simp [Same]
  | cons a L ih =>
    rw [Tri] at t
    refine (ih t.1 e.tail).cons ?_
    have q := t.2 s u v e.tail
    unfold diff at q
    rw [e a (by simp)] at q
    exact (show ∀ x y z : Bool, (x ^^ y) = (x ^^ z) → y=z by decide) _ _ _ q

private theorem split (h : Uses (c::L) f) :
    ∃ a b : Test, Uses L a ∧ Uses L b ∧ ∀ w, f w = (a w ^^ (c w && b w)) := by
  classical
  let f' (d : Bool) (u : Word) := decide (∃ v, Same L u v ∧ c v = d ∧ f v = true)
  have use (d : Bool) : Uses L (f' d) := by
    intro u v e
    unfold f'
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨w,q,k,j⟩
      exact ⟨w,e.symm.trans q,k,j⟩
    · rintro ⟨w,q,k,j⟩
      exact ⟨w,e.trans q,k,j⟩
  have val (w : Word) : f' (c w) w = f w := by
    unfold f'
    cases eq : f w with
    | true =>
      exact decide_eq_true ⟨w, Same.refl _ _,rfl,eq⟩
    | false =>
      apply decide_eq_false
      rintro ⟨v,q,j,k⟩
      have d := h w v (q.cons j.symm)
      rw [eq,k] at d
      contradiction
  refine ⟨f' false, fun w => f' false w ^^ f' true w, use _, ?_, ?_⟩
  · intro u v e
    dsimp only
    rw [use false u v e, use true u v e]
  · intro w
    rw [← val w]
    cases c w <;> simp [← Bool.xor_assoc]

theorem differences_append (p q : Word) (f : Test) :
    differences (p++q) f = differences p (differences q f) := by
  induction p with
  | nil => rfl
  | cons s p ih => exact congrArg (diff s) ih

private theorem lower (t : Tri L) (q : ∀ s, Uses L (diff s c))
    {a b : Test} (ha : Uses L a) (hb : Uses L b)
    (e : ∀ w, f w = (a w ^^ (c w && b w))) (z : Word) :
    ∃ d : Test, Uses L d ∧ Uses L (differences z b) ∧
      ∀ w, differences z f w = (d w ^^ (c w && differences z b w)) := by
  induction z with
  | nil => exact ⟨a,ha,hb,e⟩
  | cons s z ih =>
    obtain ⟨d,hd,hb',u⟩ := ih
    refine ⟨fun w => diff s d w ^^ (diff s c w && differences z b (w++[s])), ?_, ?_, ?_⟩
    · intro i j r
      dsimp only
      have val : diff s d i = diff s d j := by
        unfold diff
        rw [hd i j r, hd _ _ (t.append r s)]
      rw [val,q s i j r,hb' _ _ (t.append r s)]
    · intro i j r
      rw [differences]
      unfold diff
      rw [hb' i j r,hb' _ _ (t.append r s)]
    · intro w
      rw [differences,differences]
      unfold diff
      dsimp only
      rw [u,u]
      exact (show ∀ a b c d p q : Bool,
        ((a ^^ (c && p)) ^^ (b ^^ (d && q))) =
        ((a ^^ b ^^ ((c ^^ d) && q)) ^^ (c && (p ^^ q))) by decide) _ _ _ _ _ _

/-- No commutativity is assumed of the successive appended actions. -/
theorem Tri.kill (t : Tri L) (h : Uses L f) (z : Word) (len : 2^L.length ≤ z.length) :
    ∀ w, differences z f w = false := by
  induction L generalizing z f with
  | nil =>
    cases z with
    | nil => simp at len
    | cons s z =>
      have eq : ∀ w v, differences z f w = differences z f v := by
        clear len
        induction z with
        | nil => exact fun w v => h _ _ (by simp [Same])
        | cons a z ih =>
          intro w v
          rw [differences]
          unfold diff
          rw [ih w v,ih (w++[a]) (v++[a])]
      intro w
      rw [differences]
      unfold diff
      rw [eq w (w++[s]),Bool.xor_self]
  | cons c l ih =>
    rw [Tri] at t
    rw [List.length_cons,Nat.pow_succ,Nat.mul_two] at len
    let k := 2^l.length
    obtain ⟨a,b,ha,hb,e⟩ := split h
    obtain ⟨d,hd,_,r⟩ := lower t.1 t.2 ha hb e (z.drop k)
    have ez := ih t.1 hb (z.drop k) (by rw [List.length_drop]; unfold k; omega)
    have eq : differences (z.drop k) f = d := by
      funext w
      simp [r,ez]
    rw [← List.take_append_drop k z,differences_append,eq]
    exact ih t.1 hd (z.take k) (by rw [List.length_take]; unfold k; omega)

end Rule30.Transit
