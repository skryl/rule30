import Rule30.TransitFetchWindow

/-!
A two-tick comparison controls the next command. The next four
preparations give the three operands and a literal zero at the
start of this command. Only its incoming flag depends on earlier
commands.
-/
namespace Rule30.Transit.Fetch
open Ruler (frame)
open Spool (wire)

structure Check where
  d : Bool
  p : Bool
  q : Bool

def Check.update (a : Check) (b : Bool) := a.d ^^ (b && (a.p == a.q))
def Check.cells (a : Check) : Nat → Bool
  | 0 => false
  | 1 => a.q
  | 2 => a.p ^^ a.q
  | _ => a.d ^^ (a.p || a.q)

def Check.In (a : Check) (x : Row) :=
  x (-6)=a.d ∧ x (-5)=a.p ∧ x (-4)=a.q ∧ x (-3)=false

def Check.Trace (a : Check) (x : Row) :=
  a.In x ∧ frame x 1 (-6)=(a.d ^^ (a.p || a.q)) ∧
  frame x 1 (-5)=(a.p ^^ a.q) ∧ frame x 1 (-4)=(a.q ^^ x (-2)) ∧
  frame x 2 (-6)=a.update (x (-2))

variable {x : Row} {a : Check}

theorem placed (h : Ready x a.cells 4) : a.In x := by
  have h0 : x (-3)=false := h 0 (by decide)
  have h1 : x (-4)=a.q := h 1 (by decide)
  have h2 : frame x 1 (-5)=(a.p ^^ a.q) := h 2 (by decide)
  have h3 : frame x 1 (-6)=(a.d ^^ (a.p || a.q)) := h 3 (by decide)
  rw [HeadPilot.tick,Ruler.origin] at h2 h3
  change (x (-5) ^^ (x (-4) || x (-3)))=_ at h2
  change (x (-6) ^^ (x (-5) || x (-4)))=_ at h3
  rw [h0,h1,Bool.or_false,Bool.xor_left_inj] at h2
  rw [h2,h1,Bool.xor_left_inj] at h3
  exact ⟨h3,h2,h1,h0⟩

theorem applyCheck (h : a.In x) : a.Trace x := by
  refine ⟨h,?_⟩
  obtain ⟨h0,h1,h2,h3⟩ := h
  have w0 : frame x 1 (-6)=(a.d ^^ (a.p || a.q)) := by
    rw [HeadPilot.tick,Ruler.origin]
    change (x (-6) ^^ (x (-5) || x (-4)))=_
    rw [h0,h1,h2]
  have w1 : frame x 1 (-5)=(a.p ^^ a.q) := by
    rw [HeadPilot.tick,Ruler.origin]
    change (x (-5) ^^ (x (-4) || x (-3)))=_
    rw [h1,h2,h3,Bool.or_false]
  have w2 : frame x 1 (-4)=(a.q ^^ x (-2)) := by
    rw [HeadPilot.tick,Ruler.origin]
    change (x (-4) ^^ (x (-3) || x (-2)))=_
    rw [h2,h3,Bool.false_or]
  refine ⟨w0,w1,w2,?_⟩
  rw [HeadPilot.tick]
  change localRule (frame x 1 (-6)) (frame x 1 (-5)) (frame x 1 (-4))=_
  rw [w0,w1,w2]
  obtain ⟨d,p,q⟩ := a
  cases d <;> cases p <;> cases q <;> cases x (-2) <;> decide

end Rule30.Transit.Fetch
