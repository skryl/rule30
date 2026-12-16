import Rule30.CollisionPolynomial

/-! Every signed sum gets a fixed sixteen-site zero test by
running the product of the polynomial with itself. The commands
contain copies of input factors. Signs are structural constants. -/
namespace Rule30.Collision.Polynomial
open Packet Weighted Cutoff Ruler

def square (p : Poly) := times p p
def loss (p : Poly) := (value p).natAbs*(value p).natAbs
def cost (p : Poly) := 216*size p
def install (p : Poly) := board (cost p) (program p)
def input (p : Poly) := install (square p)
def ring (p : Poly) := due (cost (square p))

theorem squared (p : Poly) : value (square p)=↑(loss p) := by
  rw [loss,square,product,Int.natAbs_mul_self]

theorem atZero (p : Poly) : loss p=0 ↔ value p=0 := by
  rw [loss,Nat.mul_eq_zero,or_self,Int.natAbs_eq_zero]

theorem atTime (p : Poly) (k : Nat) (h : value p=↑k) :
    duration 1 (program p)=cost p+60*k ∧ 60*k≤cost p := by
  obtain ⟨_,t,_,b⟩ := timed p
  unfold cost
  omega

theorem direct (p : Poly) (h : 0≤value p) (t : Nat) :
    detector.fires (run (install p) t) ↔ t=due (cost p) ∧ value p=0 := by
  obtain ⟨a,b⟩ := atTime p (value p).toNat (Int.toNat_of_nonneg h).symm
  rw [install,Cutoff.exact (timed p).1 a b]
  omega

theorem exact (p : Poly) (t : Nat) :
    detector.fires (run (input p) t) ↔ t=ring p ∧ value p=0 := by
  rw [input,direct _ (by rw [squared];omega),squared,ring,←atZero]
  omega

theorem stationary (p : Poly) : detector.eventually (input p) ↔ value p=0 := by
  simp only [Detector.eventually,exact,exists_eq_left]

theorem arithmetic (p : Poly) :
    result 1 (program (square p))=1 ∧
    duration 1 (program (square p))=cost (square p)+60*loss p ∧
    cells (program (square p))=326*size (square p) :=
  ⟨(timed _).1,(atTime _ _ (squared p)).1,(timed _).2.2.1⟩

def west (p : Poly) := Cutoff.west (cost (square p))
def east (p : Poly) := Cutoff.east (cost (square p)) (program (square p))

theorem exteriors (p : Poly) :
    HiddenTile.Restart.Past (input p) (west p) ∧
    ∀i : Int, east p≤i → input p i=background (i-east p) :=
  ⟨Cutoff.left _ _,Cutoff.right _ _⟩

theorem equalSize (p q : Poly) (h : size (square p)=size (square q)) :
    west p=west q ∧ east p=east q ∧ ring p=ring q := by
  simp only [west,east,ring,Cutoff.east,Index.origin,cost,(arithmetic p).2.2,
    (arithmetic q).2.2,h,and_self]

end Rule30.Collision.Polynomial
