import Rule30.CompassBellApertureFiveLiteral

/-!
Produce an explicit wiring template before seeing the assignment.
Testing the zero vector and each single-coordinate vector suffices
because the previous proof restricts every cell to a signed literal.
-/
namespace Rule30.Watched.Control.Motion.Quint.Space

open Pulse.Five (Formula)

structure Wire where
  bias : Bool
  source : Option Nat
  deriving Repr, DecidableEq

def Wire.read (z : Wire) (b : List Bool) : Bool :=
  match z.source with
  | none => z.bias
  | some x => valuation b x ^^ z.bias

def base : Nat → Bool := fun _ => false
def unit (i : Nat) : Nat → Bool := fun x => decide (x=i)

def template (n : Nat) (g : (Nat → Bool) → Bool) : Wire :=
  ⟨g base,(List.range n).find? (fun i => g (unit i)!=g base)⟩

theorem read_template {g : (Nat → Bool) → Bool} (h : Signed g) (b : List Bool) :
    (template b.length g).read b=g (valuation b) := by
  rcases h with ⟨z,e⟩|⟨x,z,e⟩
  · have f : (List.range b.length).find? (fun i => g (unit i)!=g base)=none := by
      simp [List.find?_eq_none,e]
    rw [Wire.read,template];dsimp;rw [f];simp [e]
  let p := fun i => g (unit i)!=g base
  have test (i : Nat) : p i=true ↔ x=i := by
    unfold p
    rw [e,e,unit,base]
    cases z <;> simp
  change ({bias:=g base,source:=(List.range b.length).find? p} : Wire).read b=_
  cases s : (List.range b.length).find? p with
  | none =>
    have a : b.length≤x := by
      apply Nat.le_of_not_lt
      intro h
      exact List.find?_eq_none.mp s x (List.mem_range.mpr h) ((test x).mpr rfl)
    simp [Wire.read,e,base,valuation,List.getElem?_eq_none a]
  | some i =>
    have a := (test i).mp (List.find?_some s)
    simp [Wire.read,e,base,a]

def diagram (f : Formula Nat) (n : Nat) (j : Int) :=
  template n (fun v => row f v j)

def applyDiagram (f : Formula Nat) (b : List Bool) : Row :=
  fun j => (diagram f b.length j).read b

theorem wired (f : Formula Nat) (b : List Bool) :
    applyDiagram f b=(code f valuation).row b := by
  rw [installed]
  funext j
  exact read_template (literal f j) b

theorem computed (f : Formula Nat) (b : List Bool) :
    run (applyDiagram f b) (contact (count f)) 2=f.eval (valuation b) ∧
    if f.eval (valuation b) then First (applyDiagram f b) (report f)
    else ¬alarm.eventually (applyDiagram f b) := by
  rw [wired,installed]
  exact normal f _

theorem decided (f : Formula Nat) (b : List Bool) :
    alarm.eventually (applyDiagram f b) ↔ f.eval (valuation b)=true := by
  rw [wired,alarm_iff]

end Rule30.Watched.Control.Motion.Quint.Space
