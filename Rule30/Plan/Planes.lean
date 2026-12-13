import Rule30.Basic

/-!
Bit-parallel finite cones checked by kernel reduction. Each bit of a
natural number is a possible initial assignment. A cell has two masks,
one for possible 1s and one for possible 0s. If a lane is in both, we
have no information about that cell. This can overestimate the outputs.
-/
namespace Rule30.Plan.Planes

structure Plane where
  t : Nat
  f : Nat

def mask (n : Nat) : Nat := (1 <<< (1 <<< n)) - 1

def fixed (m : Nat) (a : Bool) : Plane :=
  if a then ⟨m,0⟩ else ⟨0,m⟩

def dup (n : Nat) (x : Nat) := x ||| (x <<< (1 <<< n))

def table : Nat → List Plane
  | 0 => []
  | n+1 => ⟨mask n <<< (1 <<< n), mask n⟩ ::
    (table n).map (fun x => ⟨dup n x.t, dup n x.f⟩)

def update (a b c : Plane) : Plane :=
  let p := b.t ||| c.t
  let q := b.f &&& c.f
  ⟨(a.t &&& q) ||| (a.f &&& p), (a.t &&& p) ||| (a.f &&& q)⟩

def shrink : List Plane → List Plane
  | a::b::c::t => update a b c :: shrink (b::c::t)
  | _ => []

def ev (xs : List Plane) : Nat → List Plane
  | 0 => xs
  | n+1 => ev (shrink xs) n

def agrees (m : Nat) : List Plane → List Bool → Nat
  | a::us,b::vs => (if b then a.t else a.f) &&& agrees m us vs
  | [],[] => m
  | _,_ => 0

/-- Lane i admits bit b. -/
def admits (i : Nat) (a : Plane) (b : Bool) :=
  (if b then a.t else a.f).testBit i = true

inductive Covers (i : Nat) : List Plane → List Bool → Prop
  | nil : Covers i [] []
  | cons {a b u v} : admits i a b → Covers i u v → Covers i (a::u) (b::v)

variable {i m : Nat}

theorem Covers.append {u v u' v'} (h : Covers i u v) (h' : Covers i u' v') :
    Covers i (u ++ u') (v ++ v') := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact .cons a ih

theorem Covers.drop {u v} (h : Covers i u v) (k : Nat) :
    Covers i (u.drop k) (v.drop k) := by
  induction h generalizing k with
  | nil => simp; exact .nil
  | cons a h ih =>
    cases k with
    | zero => exact .cons a h
    | succ k => exact ih k

theorem Covers.take {u v} (h : Covers i u v) (k : Nat) :
    Covers i (u.take k) (v.take k) := by
  induction h generalizing k with
  | nil => simp; exact .nil
  | cons a h ih =>
    cases k with
    | zero => exact .nil
    | succ k => exact .cons a (ih k)

theorem covers_fixed (hm : m.testBit i = true) (v : List Bool) :
    Covers i (v.map (fixed m)) v := by
  induction v with
  | nil => exact .nil
  | cons a _ ih => exact .cons (by cases a <;> exact hm) ih

theorem covers_free (hm : m.testBit i = true) (v : List Bool) :
    Covers i (List.replicate v.length ⟨m,m⟩) v := by
  induction v with
  | nil => exact .nil
  | cons a _ ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .cons (by cases a <;> exact hm) ih

private theorem duplicate {u v} (h : Covers i u v) (n j : Nat)
    (hj : j = i ∨ j = i + 2^n) :
    Covers j (u.map fun x => ⟨dup n x.t, dup n x.f⟩) v := by
  induction h with
  | nil => exact .nil
  | @cons a b u v aok _ ih =>
    refine .cons ?_ ih
    cases b <;> rcases hj with rfl | rfl <;>
      simp [admits, dup, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.one_shiftLeft] at aok ⊢ <;>
      simp [aok]

theorem mask_bit {n : Nat} (hi : i < 2^n) : (mask n).testBit i = true := by
  simp [mask, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, hi]

/-- Every input of length n appears in a lane of the table. -/
theorem exhaustive (v : List Bool) :
    ∃ i < 2^v.length, Covers i (table v.length) v := by
  induction v with
  | nil => exact ⟨0, by decide, .nil⟩
  | cons a v ih =>
    obtain ⟨i, hi, h⟩ := ih
    rw [List.length_cons, table, Nat.pow_succ]
    cases a with
    | false =>
      exact ⟨i, by omega, .cons (mask_bit hi) (duplicate h _ _ (Or.inl rfl))⟩
    | true =>
      refine ⟨i + 2^v.length, by omega, .cons ?_ (duplicate h _ _ (Or.inr rfl))⟩
      simp [admits, Nat.testBit_shiftLeft, Nat.one_shiftLeft, mask_bit hi]

private theorem update_sound {a b c x y z} (ha : admits i a x)
    (hb : admits i b y) (hc : admits i c z) :
    admits i (update a b c) (localRule x y z) := by
  cases x <;> cases y <;> cases z <;>
    simp [admits, update, localRule, Nat.testBit_or, Nat.testBit_and] at ha hb hc ⊢ <;>
    simp [ha, hb, hc]

/-- A window on the integer line starting at j, in increasing site order. -/
def slice (x : Row) (j : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x j :: slice x (j+1) n

@[simp] theorem length_slice (x : Row) (j : Int) (n : Nat) : (slice x j n).length = n := by
  induction n generalizing j <;> simp_all [slice]

theorem get_slice (x : Row) (j : Int) (n k : Nat) (h : k < (slice x j n).length) :
    (slice x j n)[k] = x (j+k) := by
  induction n generalizing j k with
  | zero => simp at h
  | succ n ih =>
    cases k with
    | zero => simp [slice]
    | succ k =>
      simp only [slice, List.getElem_cons_succ]
      rw [ih]
      congr 1
      omega

theorem slice_drop (x : Row) (j : Int) (n k : Nat) :
    (slice x j n).drop k = slice x (j+k) (n-k) := by
  apply List.ext_getElem
  · simp
  · intro p hp hp'
    rw [List.getElem_drop, get_slice, get_slice]
    congr 1
    omega

private theorem shrink_sound {u : List Plane} {x : Row} {j : Int} {n : Nat}
    (h : Covers i u (slice x j (n+2))) :
    Covers i (shrink u) (slice (step x) (j+1) n) := by
  induction n generalizing u j with
  | zero =>
    cases h with
    | cons _ h =>
      cases h with
      | cons _ h => cases h; exact .nil
  | succ n ih =>
    cases h with
    | cons ha h =>
      have tail := ih h
      cases h with
      | cons hb h =>
        cases h with
        | cons hc _ =>
          rw [shrink, slice]
          refine .cons ?_ tail
          rw [step, Int.add_sub_cancel]
          exact update_sound ha hb hc

theorem ev_sound {u : List Plane} {x : Row} {j : Int} {n : Nat}
    (t : Nat) (h : Covers i u (slice x j (n+2*t))) :
    Covers i (ev u t) (slice (run x t) (j+t) n) := by
  induction t generalizing u x j with
  | zero => simpa [ev, run] using h
  | succ t ih =>
    rw [show n+2*(t+1) = n+2*t+2 by omega] at h
    have h' := ih (shrink_sound h)
    rw [ev, show t+1 = 1+t by omega, run_add, show j+↑(1+t) = j+1+t by omega]
    exact h'

theorem agrees_sound {u v} (h : Covers i u v) (hm : m.testBit i = true) :
    (agrees m u v).testBit i = true := by
  induction h with
  | nil => exact hm
  | cons bit _ ih => unfold admits at bit; simp [agrees, Nat.testBit_and, bit, ih]

end Rule30.Plan.Planes
