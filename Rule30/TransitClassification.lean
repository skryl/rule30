import Rule30.TransitSignature
import Rule30.TransitFullGate

/-!
The Boolean differences are a complete description of the action
table on a finite strip with free controls. This file builds the
control word one cell at a time while preserving its time residue.
-/
namespace Rule30.Controlled.Exact
open Arithmetic

structure Partial (m L n : Nat) (f : Transform) where
  word : Transit.Word
  time : word.length % 2^m = L % 2^m
  correct : ∀ x, Agree n (scan word x) (f x)

variable {m n L : Nat} {f : Transform}

def Partial.start (m L : Nat) (f : Transform) : Partial m L 0 f :=
  ⟨List.replicate L (false,false),by simp,fun _ _ h => by omega⟩

theorem Partial.same_time (a : Partial m L n f) : Signature m L (scan a.word) := by
  apply (recorded m a.word).retime (h:=m) _ a.time
  have := Nat.lt_two_pow_self (n:=m+1)
  omega

def inverse (m : Nat) (w : Transit.Word) := iterate (scan w) (2^m-1)

theorem inverse_law (m : Nat) (w : Transit.Word) : Unitriangular (inverse m w) :=
  (packet w).power _

theorem left_inverse (m : Nat) (w : Transit.Word) (x : Tape) :
    Agree m (inverse m w (scan w x)) x := by
  have h := (packet w).exponent m x
  rw [show 2^m = 1+(2^m-1) by have := Nat.pow_pos (a:=2) (n:=m) (by decide);omega,
    iterate_add] at h
  exact h

def mistake (f g : Transform) (n : Nat) := plus (column f n) (column g n)

theorem repaired (f g : Transform) (n : Nat) (x : Tape) :
    (g x n ^^ mistake f g n x) = f x n := by
  unfold mistake plus column
  cases f x n <;> cases g x n <;> rfl

def Partial.repair (a : Partial m L n f) (u : Unitriangular f)
    (s : Signature m L f) (lt : n < m) : Partial m L (n+1) f :=
  let g := scan a.word
  let b := mistake f g n
  let c := b ∘ inverse m a.word
  have legal : Admissible n b := compare_legal u (packet _) s a.same_time lt
  let z := gateProgram n c (legal.after (inverse_law _ _))
  { word := a.word ++ z.program.word m
    time := by
      rw [List.length_append,Nat.add_mod,Nat.mod_eq_zero_of_dvd (z.duration _),
        Nat.add_zero,Nat.mod_mod,a.time]
    correct := by
      intro x j hj
      rw [scan_append,z.program.correct m _ j (by omega)]
      by_cases eq : j=n
      · subst j
        rw [gate,put_here]
        have same : c (g x) = b x :=
          legal.small _ _ (fun i hi => left_inverse m a.word x i (by omega))
        change (g x n ^^ c (g x)) = f x n
        rw [same]
        exact repaired _ _ _ _
      rw [gate,put_other eq]
      exact a.correct _ _ (by omega) }

def build (m L : Nat) (f : Transform) (u : Unitriangular f) (s : Signature m L f) :
    (n : Nat) → n ≤ m → Partial m L n f
  | 0, _ => Partial.start _ _ _
  | n+1, h => (build m L f u s n (by omega)).repair u s h

def realize (m L : Nat) (f : Transform) (u : Unitriangular f) (s : Signature m L f) :=
  build m L f u s m (Nat.le_refl _)

theorem output (m L : Nat) (f : Transform) (u : Unitriangular f) (s : Signature m L f)
    (x : Tape) (i : Nat) (hi : i < m) :
    scan (realize m L f u s).word x i = f x i :=
  (realize m L f u s).correct _ _ hi

theorem duration (m L : Nat) (f : Transform) (u : Unitriangular f) (s : Signature m L f) :
    (realize m L f u s).word.length % 2^m = L % 2^m :=
  (realize m L f u s).time

theorem congruent {u v : Transform} (h : ∀ x, Agree m (u x) (v x))
    (s : Signature m L u) : Signature m L v := by
  intro i r lt x
  have same : column u (i+2*r) = column v (i+2*r) := by
    funext y
    rw [column,column,h y _ lt]
  rw [← same,s i r lt]

theorem classification (u : Unitriangular f) :
    Signature m L f ↔
      ∃ w : Transit.Word, w.length % 2^m = L % 2^m ∧ ∀ x, Agree m (scan w x) (f x) := by
  constructor
  · intro e
    exact ⟨(realize _ _ _ u e).word,duration _ _ _ u e,output _ _ _ u e⟩
  · rintro ⟨w,t,a⟩
    exact congruent a (Partial.same_time (m:=m) (L:=L) (n:=m) (f:=f) ⟨w,t,a⟩)

theorem some_length (u : Unitriangular f) :
    (∃ w : Transit.Word, ∀ x, Agree m (scan w x) (f x)) ↔ ∃ L, Signature m L f := by
  constructor
  · rintro ⟨w,a⟩
    exact ⟨w.length,congruent a (recorded _ _)⟩
  · rintro ⟨L,e⟩
    exact ⟨_,output m L f u e⟩

end Rule30.Controlled.Exact
