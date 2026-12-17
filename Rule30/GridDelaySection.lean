import Rule30.GridDelayLadder
import Rule30.TransitLagWrite

/-!
Every prefix of the register indexes a physical interval immediately
above the next target. These intervals arise on the orbit. The carry
law holds when the whole interval is transplanted, independently of
the old target and the rest of the western tape. After a full return
the interval itself has been restored and the target has toggled.
-/
namespace Rule30.Grid.DelayWord.Ladder
open Transit
open Transit.Front (Rays find)
open Ruler (frame)
open Ruler.Tapped.Flow (Bits Digital)

variable {x : Row} {p : Nat} {r : Nat → Int}

def lines (x : Row) (p : Nat) (r : Nat → Int) (i t : Nat) : Bits :=
  Transit.Front.sample x p r i t

theorem digital (h : Rays x p r) (i t : Nat) : Digital (lines x p r i t) := by
  intro n m
  exact h.invert i t m n

def generated (x : Row) (p : Nat) (r : Nat → Int) (i t n : Nat) (w : Nat → Bool) : Row :=
  phase x p i t (find x p r i t w n)

/-- Copy only the interval (r[i+n], r[i]]. -/
def transplant (x : Row) (p : Nat) (r : Nat → Int) (i t n : Nat) (w : Nat → Bool)
    (z : Row) : Row := fun j =>
  if r (i+n)<j ∧ j≤r i then generated x p r i t n w j else z j

theorem same_piece (h : Rays x p r) (i t n m : Nat) :
    ∀ j>r (i+n), phase x p i t m j=
      generated x p r i t n (lines x p r i t m) j := by
  let q := m%2^n
  let b := m/2^n
  have e : q+2^n*b=m := Nat.mod_add_div ..
  have f : find x p r i t (lines x p r i t m) n=q := by
    apply h.unique (Nat.mod_lt _ (Nat.two_pow_pos _))
    intro j l
    have a := h.periodic i t q n b j l
    rw [e] at a
    exact a.symm
  intro j l
  rw [generated,f,phase,phase]
  have z := h.right (i+n) (t+delay p i*q) b l
  rw [Nat.pow_add,←Nat.mul_assoc p,Nat.mul_assoc (p*2^i),Nat.add_assoc,
    delay,←Nat.mul_add,e] at z
  exact z

theorem unedited (h : Rays x p r) (i t n m : Nat) :
    let y := phase x p i t m
    transplant x p r i t n (lines x p r i t m) y=y := by
  funext j
  unfold transplant
  split
  next g => exact (same_piece h i t n m j g.1).symm
  rfl

theorem top_eq (h : Rays x p r) (i t n : Nat) (w : Nat → Bool) (z : Row)
    (g : ∀ j>r i,z j=frame x t j) :
    ∀ j>r (i+n),transplant x p r i t n w z j=generated x p r i t n w j := by
  intro j l
  rw [transplant]
  split
  · rfl
  next d => rw [generated,g _ (by omega),stable h _ _ _ _ (by omega)]

theorem effect (h : Rays x p r) (i t n : Nat) (w : Nat → Bool) (z : Row)
    (g : ∀ j>r i,z j=frame x t j) :
    let f := lines x p r i t
    frame (transplant x p r i t n w z) (delay p i) (r (i+n))=
      (z (r (i+n)) ^^ Lag.lookup f f n w) := by
  let f := lines x p r i t
  let m := find x p r i t w n
  have u : f (m+1) n=(f m n ^^ Lag.lookup f f n w) := by
    have q : Digital f := digital h i t
    rw [←Lag.advance.follows q,Lag.advance]
    exact congrArg _ (Lag.lookup.low f f n _ _ (h.finds i t n w).2)
  dsimp only
  rw [toggle (top_eq h i t n w z g),generated,←next,transplant,if_neg (by omega)]
  change (z (r (i+n)) ^^ f (m+1) n ^^ f m n)=(z (r (i+n)) ^^ Lag.lookup f f n w)
  rw [u]
  exact (show ∀ a b c : Bool,(a ^^ (b ^^ c) ^^ b)=(a ^^ c) by decide) _ _ _

theorem reusable (h : Rays x p r) (i t n : Nat) (w : Nat → Bool) (z : Row)
    (g : ∀ j>r i,z j=frame x t j) :
    let y := transplant x p r i t n w z
    Rightmost (frame y (delay p i*2^n)) y (r (i+n)) := by
  let y := transplant x p r i t n w z
  let b := t+delay p i*find x p r i t w n
  have q : ∀ j>r (i+n),y j=frame x b j := top_eq h i t n w z g
  have d : delay p i*2^n=p*2^(i+n) := by rw [delay,Nat.pow_add,Nat.mul_assoc]
  dsimp only
  rw [d]
  constructor
  · rw [toggle q,←Ruler.add,h.flip]
    exact (show ∀ u v : Bool,(u ^^ (!v) ^^ v)≠u by decide) _ _
  intro j l
  have a : ∀ k≥j,y k=frame x b k := fun k f => q k (by omega)
  rw [Ruler.same a _ _ (Int.le_refl _),←Ruler.add]
  exact ((h.shift (i+n) b).2 j l).trans (q j l).symm

/-- Arbitrary two lower addresses can control a signed AND on the
target through four genuine interval words in one common context. -/
theorem select (h : Rays x p r) (i t : Nat) {a b n : Nat} (l : a<b) (u : b<n) :
    ∃ aux left right bias,∀ c d (z : Row), (∀ j>r i,z j=frame x t j) →
      frame (transplant x p r i t n (Lag.branch aux a b c d) z)
        (delay p i) (r (i+n))=
        (z (r (i+n)) ^^ (bias ^^ ((c ^^ left) && (d ^^ right)))) := by
  have f := digital h i t
  obtain ⟨aux,w,v,bias,cond⟩ := Lag.gate (Lag.lookup.odd f f n) l u
  refine ⟨aux,w,v,bias,?_⟩
  intro c d z g
  rw [effect h _ _ _ _ _ g,cond c d]

end Rule30.Grid.DelayWord.Ladder
