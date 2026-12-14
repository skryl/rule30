import Rule30.TransitLiftSum

/-!
At the next cell the admissible toggles either all sum to zero
over the prefix orbit, or a single admissible mask interchanges
the two possible next return bits. This test needs only the earlier
doubling decisions.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic

def openBit (b : Tape) : Nat → Bool
  | 0 => true
  | 1 => true
  | n+2 => if b (n+1) then if b n then false else openBit b n else true

def Can (f : Transform) (x : Tape) (n : Nat) : Prop :=
  ∃ c, Admissible n c ∧ total f x n c = true

variable {f : Transform} {x : Tape} {n : Nat}

theorem after_zero (u : Unitriangular f) (a : tap f x n = false) : Can f x (n+1) :=
  ⟨_,no_last (marker_small n x),(sum_stay a _).trans (sum_marker u x n)⟩

theorem after_pair (u : Unitriangular f) (a : tap f x (n+1) = true) :
    Can f x (n+2) ↔ tap f x n = false ∧ Can f x n := by
  constructor
  · rintro ⟨c,s,h⟩
    rw [sum_double u a s.small] at h
    cases b : tap f x n with
    | true => rw [sum_cancel u b s.2.small] at h;contradiction
    | false => exact ⟨rfl,_,s.2,(sum_stay b _).symm.trans h⟩
  rintro ⟨b,c,s,h⟩
  refine ⟨_,s.top,?_⟩
  rw [sum_double u a s.top.small,sum_stay b,coefficient (s.small.mono (by omega)),h]

theorem can_iff (u : Unitriangular f) (x : Tape) (n : Nat) :
    Can f x n ↔ openBit (tap f x) n = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨fun _ => rfl,fun _ => ⟨_,marker_small 0 x,sum_marker u x 0⟩⟩
    | 1 => exact ⟨fun _ => rfl,fun _ => ⟨_,marker_small 1 x,sum_marker u x 1⟩⟩
    | n+2 =>
      rw [openBit]
      cases b : tap f x (n+1) with
      | false => exact ⟨fun _ => rfl,fun _ => after_zero u b⟩
      | true =>
        rw [after_pair u b,ih n (by omega)]
        cases tap f x n <;> simp

theorem openBit_same {a b : Tape} (e : Agree n a b) :
    openBit a n = openBit b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      rw [openBit,openBit,e n (by omega),e (n+1) (by omega),
        ih n (by omega) (fun _ h => e _ (by omega))]

theorem forced (u : Unitriangular f) (z : openBit (tap f x) n = false)
    {c : Test} (s : Admissible n c) : total f x n c = false := by
  cases h : total f x n c with
  | false => rfl
  | true => rw [(can_iff u x n).mp ⟨c,s,h⟩] at z;contradiction

theorem interchange (u : Unitriangular f) (z : openBit (tap f x) n = true) :
    ∃ c, Admissible n c ∧ ∀ b, total f x n (plus c b) = !total f x n b := by
  obtain ⟨c,s,h⟩ := (can_iff u x n).mpr z
  refine ⟨c,s,fun b => ?_⟩
  rw [total_plus,h]
  cases total f x n b <;> rfl

def Flat (m : Nat) (f : Transform) := ∀ n, n<m → Admissible n (toggle f n)

def Fits (m : Nat) (b : Tape) := ∀ n, n<m → openBit b n = false → b n = false

theorem flat_iff {m : Nat} (u : Unitriangular f) : Flat m f ↔ Signature m 0 f := by
  have idu : Unitriangular id := fun _ _ _ _ => rfl
  have ids : Signature m 0 id := recorded m []
  constructor
  · intro p i r hi x
    have e : column f (i+2*r) =
        plus (column id (i+2*r)) (toggle f (i+2*r)) := by
      funext y
      exact (show ∀ a b : Bool, (!a) = (!b ^^ (a ^^ b)) by decide) _ _
    rw [e,chain_plus,Codes.vanished _ _ _ (p _ hi),plus,ids i r hi,Bool.xor_false]
  intro s n hi
  have e : toggle f n = plus (column f n) (column id n) := by
    funext y
    exact (show ∀ a b : Bool, (a ^^ b) = (!a ^^ !b) by decide) _ _
  rw [e]
  exact compare_legal u idu s ids hi

theorem fits {m : Nat} (u : Unitriangular f) (h : Flat m f) (x : Tape) :
    Fits m (tap f x) := by
  intro i hi z
  rw [← total_toggle]
  exact forced u z (h _ hi)

end Rule30.Controlled.Exact.Lift
