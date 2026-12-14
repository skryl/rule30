import Rule30.TransitWestPhase

/-!
A single receiver bit beside a returning source. The source controls
the receiver at every tick. The two halves of the control period mask
opposite visits, allowing the receiver to record the complete pair of
signals exposed to its left.
-/
namespace Rule30.Listen
open Ruler (frame)

/-- Everything to the right of j returns in p ticks. At j itself
the returned bit is complemented. The delay must be even. -/
structure Clock (x : Row) (j : Int) (p : Nat) : Prop where
  edge : Rightmost (frame x p) x j
  even : p%2=0

abbrev Film := Nat → Bool

/-- The raw cell just outside the source, following a right-moving ray. -/
def record (x : Row) (j : Int) : Film := fun t => frame x t (j-1)

def change (w : Film) (t : Nat) := w t ^^ w (t+1)

variable {x y : Row} {j k : Int} {p t : Nat}

theorem write (x : Row) (j : Int) (t : Nat) :
    record x j (t+1)=(record x j t ^^ (frame x t j || frame x t (j+1))) := by
  rw [record,Transit.West.tick,show j-1+1=j by omega,show j-1+2=j+1 by omega]
  rfl

theorem action (x : Row) (j : Int) (t : Nat) :
    change (record x j) t=(frame x t j || frame x t (j+1)) := by
  rw [change,write]
  exact (show ∀ a b : Bool, (a ^^ (a ^^ b))=b by decide) _ _

/-- A high neighbor makes the leading bit toggle on the following tick. -/
theorem high (t : Nat) (one : frame x t (j+1)=true) :
    frame x (t+1) j= !frame x t j := by
  rw [Transit.West.tick,one]
  simp [localRule]

theorem listening {r : Nat → Int} (h : Transit.Front.Rays x 1 r) (n : Nat) :
    Clock x (r (n+1)) (2^(n+1)) where
  edge := by simpa only [Nat.one_mul] using h (n+1)
  even := by rw [Nat.pow_succ]; omega

namespace Clock
variable (h : Clock x j p)
include h

theorem pos : 0<p := by
  have a := h.edge.1
  by_cases e : p=0
  · rw [e,Ruler.origin] at a
    exact False.elim (a rfl)
  omega

theorem shift (t : Nat) : Rightmost (frame x (t+p)) (frame x t) j := by
  rw [Nat.add_comm,Ruler.add]
  exact Ruler.front h.edge t

theorem flip (t : Nat) : frame x (t+p) j= !frame x t j :=
  (show ∀ a b : Bool, a≠b → a= !b by decide) _ _ (h.shift t).1

theorem again (t : Nat) (a : Int) (l : j≤a) :
    frame x (t+2*p) a=frame x t a := by
  rw [Nat.two_mul,← Nat.add_assoc]
  rcases (show j=a ∨ j<a by omega) with rfl|lt
  · rw [h.flip,h.flip,Bool.not_not]
  · rw [(h.shift _).2 a lt,(h.shift _).2 a lt]

theorem cycles (t : Nat) :
    change (record x j) (t+2*p) = change (record x j) t := by
  rw [action,action,h.again _ _ (by omega),h.again _ _ (by omega)]

/-- Read the neighbor from four raw observations at one ray. -/
theorem read (t : Nat) :
    (change (record x j) t && change (record x j) (t+p)) = frame x t (j+1) := by
  rw [action,action,h.flip,(h.shift t).2 _ (by omega)]
  exact (show ∀ a b : Bool, ((a || b) && ((!a) || b))=b by decide) _ _

omit h in
private theorem always_high (t n : Nat)
    (one : ∀ i<n, frame x (t+i) (j+1)=true) :
    frame x (t+n) j=(frame x t j ^^ decide (n%2=1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,high _ (one _ (by omega)),ih (fun i a => one i (by omega))]
    rw [show decide ((n+1)%2=1)= !decide (n%2=1) by
      by_cases m : n%2=1
      · simp [m,show (n+1)%2=0 by omega]
      · simp [m,show (n+1)%2=1 by omega]]
    cases frame x t j <;> cases decide (n%2=1) <;> rfl

/-- A clear neighbor is guaranteed in every p-tick interval. -/
theorem clear (t : Nat) : ∃ i<p, frame x (t+i) (j+1)=false := by
  apply Classical.byContradiction
  intro no
  have one (i : Nat) (a : i<p) : frame x (t+i) (j+1)=true := by
    cases e : frame x (t+i) (j+1)
    · exact False.elim (no ⟨i,a,e⟩)
    · rfl
  have v:=always_high t p one
  rw [h.flip,h.even] at v
  cases h0: frame x t j <;> simp [h0] at v

end Clock
end Rule30.Listen
