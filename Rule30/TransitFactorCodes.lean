import Rule30.TransitFactorInverse

/-!
A table has a unique code built by recursively taking both
factors. At a blocked node no bit is spent at the root. The
two subcodes always occupy disjoint blocks.
-/
namespace Rule30.Controlled.Exact.Lift.Factor
open Arithmetic Codes

def size : Nat → Phase → Nat
  | 0, _ => 0
  | n+1, s => s.allowed.toNat + (size n (s.advance false) + size n (s.advance true))

def top (s : Phase) (a : Tape) := s.allowed && a 0

def unpack : Nat → Phase → Tape → Tape → Transform
  | 0, _, _, _ => id
  | n+1, s, x, a =>
    let u := s.advance false
    let v := s.advance true
    let y := shift s.allowed.toNat a
    assemble n (top s a) (x 0) (unpack n u (rest x) y)
      (unpack n v (rest x) (shift (size n u) y))

theorem legal (n : Nat) (s : Phase) (x a : Tape) : Profile s n (unpack n s x a) := by
  induction n generalizing s x a with
  | zero => exact ⟨fun _ _ _ _ => rfl,flat_id _,fun i hi => by omega⟩
  | succ n ih =>
    rw [unpack]
    exact build_profile _ (fun z => by simp [top,z]) (ih _ _ _) (ih _ _ _)

variable {s : Phase} {n : Nat} {f : Transform} {a b : Tape}

theorem top_same (s : Phase) (a b : Tape) :
    top s a = top s b ↔ Agree s.allowed.toNat a b := by
  unfold top
  cases s.allowed
  · exact ⟨fun _ i hi => by simp at hi, fun _ => rfl⟩
  exact ⟨fun h i hi => by simp at hi;rw [hi];exact h,fun h => h 0 (by decide)⟩

theorem unpack_table (t : Unitriangular f) (x a : Tape) :
    Same (n+1) (unpack (n+1) s x a) f ↔
      top s a = chi f 0 ∧
      Same n (unpack n (s.advance false) (rest x) (shift s.allowed.toNat a))
        (factors (x 0) f false) ∧
      Same n (unpack n (s.advance true) (rest x)
        (shift (size n (s.advance false)) (shift s.allowed.toNat a)))
        (factors (x 0) f true) := by
  rw [unpack]
  exact assembled_table (legal _ _ _ _).tri (legal _ _ _ _).tri t

theorem unique (n : Nat) (s : Phase) (x a b : Tape) :
    Same n (unpack n s x a) (unpack n s x b) ↔ Agree (size n s) a b := by
  induction n generalizing s x a b with
  | zero => exact ⟨fun _ _ hi => by simp [size] at hi,fun _ => Same.refl _ _⟩
  | succ n ih =>
    rw [unpack_table (legal _ _ _ _).tri,size,split,split,
      ← ih (s.advance false) (rest x),← ih (s.advance true) (rest x)]
    have h := (unpack_table (s:=s) (legal (n+1) s x b).tri x b).mp (Same.refl _ _)
    rw [h.1.symm,top_same]
    exact and_congr_right (fun _ => and_congr
      ⟨fun p => p.trans h.2.1.symm,fun p => p.trans h.2.1⟩
      ⟨fun p => p.trans h.2.2.symm,fun p => p.trans h.2.2⟩)

theorem onto (h : Profile s n f) (x : Tape) :
    ∃ a, Same n (unpack n s x a) f := by
  induction n generalizing s x f with
  | zero => exact ⟨x,fun _ _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨a,l⟩ := ih (h.first (x 0)) (rest x)
    obtain ⟨b,r⟩ := ih (h.both (x 0)) (rest x)
    let z := join (size n (s.advance false)) a b
    refine ⟨join s.allowed.toNat (fun _ => chi f 0) z,?_⟩
    rw [unpack_table h.tri,tail, (top_same _ _ _).mpr (head _ _ _)]
    refine ⟨?_,((unique n _ _ _ _).mpr (head _ _ _)).trans l,?_⟩
    · unfold top
      cases p : s.allowed with
      | false => rw [h.allowed p];rfl
      | true => rfl
    unfold z
    rwa [tail]

theorem component (n : Nat) (s : Phase) (x a : Tape) (c : Bool) :
    Same n (factors (x 0) (unpack (n+1) s x a) c)
      (unpack n (s.advance c) (rest x)
        (if c then shift (size n (s.advance false)) (shift s.allowed.toNat a)
         else shift s.allowed.toNat a)) := by
  have h := (unpack_table (s:=s) (legal (n+1) s x a).tri x a).mp (Same.refl _ _)
  cases c
  · exact h.2.1.symm
  exact h.2.2.symm

theorem firstBit (n : Nat) (s : Phase) (x a : Tape) :
    chi (unpack (n+1) s x a) 0 = top s a := by
  rw [unpack]
  exact assembled_root _ _ _ _ _

end Rule30.Controlled.Exact.Lift.Factor
