import Rule30.TwoBarringtonGate
import Rule30.TwoReachOr

/-!
A disjoint OR needs no commutator. Concatenate the subprograms using
the same target cycle. All unselected terms act by the identity on the
entire five-state packet and at most one term can turn it.
-/
namespace Rule30.Two.Reach.Unique
open Barrington
open Pulse.Five (Formula)

variable {α β : Type} {v : α → Bool}

abbrev Piece (α : Type) := Cycle → Script α

def Implements (v : α → Bool) (f : Piece α) (b : Bool) :=
  ∀ q s, runPins v (f q) s=q.effect b s

def boundedBy (f : Piece α) (n : Nat) := ∀ q, (f q).length≤n

def bit (a : α) : Piece α := fun q => test a q false

def const (b : Bool) : Piece α := fun q => if b then Barrington.fixed q else []

def meet (a b : Piece α) : Piece α := fun q =>
  let i := q.pair.1
  let j := q.pair.2
  a i ++ b j ++ a i.rev ++ b j.rev

def choose (bs : List β) (f : β → Piece α) : Piece α := fun q =>
  bs.flatMap fun b => f b q

theorem bit_ok (v : α → Bool) (a : α) : Implements v (bit a) (v a) := by
  intro q s
  rw [bit,test_ok,Bool.xor_false]

theorem const_ok (v : α → Bool) (b : Bool) : Implements v (const b) b := by
  intro q s
  cases b
  · rfl
  exact fixed_ok v q s

theorem meet_ok {a b : Piece α} {x y : Bool}
    (ha : Implements v a x) (hb : Implements v b y) :
    Implements v (meet a b) (x && y) := by
  intro q s
  simp only [meet,join,ha _ _,hb _ _]
  exact Cycle.commutator q x y s

theorem choose_ok {bs : List β} {f : β → Piece α} {g : β → Bool}
    (distinct : bs.Nodup) (ok : ∀ b, Implements v (f b) (g b))
    (exclusive : ∀ b c, g b=true → g c=true → b=c) :
    Implements v (choose bs f) (bs.any g) := by
  induction bs with
  | nil => intro q s;rfl
  | cons b bs ih =>
    obtain ⟨miss,n⟩ := List.nodup_cons.mp distinct
    intro q s
    rw [show choose (b::bs) f q=f b q++choose bs f q by rfl,join,ok b,ih n,List.any_cons]
    cases h : g b
    · rfl
    have w : bs.any g=false := List.any_eq_false.mpr (by
      intro c e z
      exact miss ((exclusive b c h z).symm ▸ e))
    rw [w]
    rfl

theorem choose_formula {bs : List β} {f : β → Piece α} {g : β → Formula α}
    (distinct : bs.Nodup) (ok : ∀ b, Implements v (f b) ((g b).eval v))
    (exclusive : ∀ b c, (g b).eval v=true → (g c).eval v=true → b=c) :
    Implements v (choose bs f) ((someTrue bs g).eval v) := by
  have e : (someTrue bs g).eval v=bs.any (fun b => (g b).eval v) := by
    rw [Bool.eq_iff_iff,some_eval,List.any_eq_true]
  rw [e]
  exact choose_ok distinct ok exclusive

theorem bit_size (a : α) : boundedBy (bit a) 10 := fun q => test_cost q false a

theorem const_size (α : Type) (b : Bool) : boundedBy (const (α:=α) b) 8 := by
  intro q
  cases b
  · exact Nat.zero_le _
  exact fixed_cost q

theorem meet_size {a b : Piece α} {i j : Nat}
    (u : boundedBy a i) (w : boundedBy b j) : boundedBy (meet a b) (2*i+2*j) := by
  intro q
  have h := u q.pair.1
  have g := u q.pair.1.rev
  have r := w q.pair.2
  have s := w q.pair.2.rev
  simp only [meet,List.length_append]
  omega

theorem choose_size {f : β → Piece α} {i : Nat} (bs : List β)
    (u : ∀ b, boundedBy (f b) i) : boundedBy (choose bs f) (bs.length*i) := by
  intro q
  unfold choose
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ i]
    exact Nat.add_le_add (u b q) ih

theorem boundedBy.weaken {f : Piece α} {i j : Nat}
    (u : boundedBy f i) (w : i≤j) : boundedBy f j := fun q => Nat.le_trans (u q) w

end Rule30.Two.Reach.Unique
