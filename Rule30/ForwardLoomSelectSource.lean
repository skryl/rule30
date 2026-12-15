import Rule30.ForwardLoomSelectScript

/-! The input DD, then the hidden letter U or D, then any
interior x and a final E. Apply arbitrary full-pass spacing.
Only the leading D is needed to recover the spacing. -/
namespace Rule30.SparseTag.Select
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)
open Depth (Walk)
open Lift (raise)

def inner (xs : Line) (b : Bool) := some false::some b::xs
def line (xs : Line) (b : Bool) := Books.line (inner xs b) false
def raw (d : Nat) (xs : Line) (b : Bool) := Lift.raw d (inner xs b) false
def size (d : Nat) (xs : Line) := Lift.size d (inner xs false)
def base (d : Nat) (xs : Line) := Lift.joint d (inner xs false)
def index (d : Nat) (xs : Line) := base d xs+14
def address (d : Nat) (xs : Line) := 3*index d xs
def decode (w : Bits) := (Lift.decode w).drop 2
def lead : Line := [some false,some false]
def rest (xs : Line) := Books.tail xs++lead
def payload (xs : Line) (b : Bool) := token (some b)++stream (rest xs)

variable (d : Nat) (xs : Line) (b : Bool)

theorem decoded : decode (raw d xs b)=xs ∧ Lift.depth (raw d xs b)=d := by
  rw [decode,raw,Lift.decoded,Lift.recovered]
  exact ⟨rfl,rfl⟩

theorem length : (raw d xs b).length=size d xs := Lift.length ..

theorem lineEq :
    line xs b=lead++(some b::Books.tail xs) := rfl

theorem classification : Books.charge (inner xs b)=0 ↔ charge xs b=0 := by
  obtain ⟨x,ys,rfl⟩ := Books.all xs
  have e : inner (Books.body x ys) b=Books.body (false::b::x) ys := rfl
  rw [e,Books.exact,exact]
  rfl

theorem source :
    Reaches (CTS.initial program (raw d xs b)) ↔ charge xs b≠0 := by
  rw [raw,Lift.source,ne_eq,classification]
  simp

theorem perpetual (h : charge xs b=0) (i : Nat) :
    ¬CTS.halted (Focus.Path.state program (raw d xs b) i) :=
  Lift.perpetual d _ ((classification xs b).mpr h) i

theorem separate : charge xs false≠0 ∨ charge xs true≠0 := by
  obtain ⟨x,ys,rfl⟩ := Books.all xs
  rw [ne_eq,ne_eq,exact,exact]
  have f := Books.reflect 1 0 (-2) x
  have h (s : Bool) : Books.push 1 (opening s) x=rank (row x s) := by
    have e := Books.stretch 1 (opening s) x
    rw [Int.natCast_one,Int.one_mul,Int.one_mul] at e
    rw [e]
    cases s <;> rfl
  rw [show (0:Int)=opening false from rfl,show (-2:Int)=opening true from rfl,
    h,h] at f
  apply Classical.or_iff_not_imp_left.mpr
  intro a c
  have g := Classical.byContradiction a (row x false) (List.mem_cons_self ..)
  have l := c (row x true) (List.mem_cons_self ..)
  unfold opening at f
  simp at f
  omega

end Rule30.SparseTag.Select
