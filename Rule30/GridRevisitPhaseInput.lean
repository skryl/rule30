import Rule30.GridRevisitPhaseMux
import Rule30.HiddenFollowPhaseInput

/-!
A concrete finite line installation with a length-only read schedule.
An independent two-bit operand H,L is conditionally updated by the
conjunction P. Site 1 reads H XOR P, then H XOR (L AND NOT P).
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Mux
open HiddenTile HiddenFollow.Phase

def data (n a : Nat) : Row := fun i =>
  if endRay n-6≤i ∧ i<endRay n then (preload n a).testBit (i-(endRay n-6)).toNat
  else false

def row (ss : List Slot) (a : Nat) : Row :=
  load (data ss.length a) (origin ss.length) (pairs ss)

def operand (h l : Bool) := 2*h.toNat+l.toNat

def Panel (y : Row) (p h l : Bool) :=
  y 0=(p ^^ (h && l)) ∧ y 1=(p ^^ h) ∧ y 2=l

theorem install (ss : List Slot) (a : Nat) :
    Installed (row ss a) (origin ss.length) (pairs ss) ∧
    Strip (row ss a) (endRay ss.length-6) 6 (preload ss.length a) := by
  refine ⟨loaded _ _ _,fun i u => ?_⟩
  rw [row,west _ _ _ _ (by rw [location];omega),data,if_pos (by omega),
      show (endRay ss.length-6+↑i-(endRay ss.length-6)).toNat=i by omega]

theorem finite (ss : List Slot) (a : Nat) (i : Int)
    (u : i<endRay ss.length-6 ∨ origin ss.length+20≤i) : row ss a i=false := by
  rcases u with v|v
  · rw [row,west _ _ _ _ (by rw [location];omega),data,if_neg (by omega)]
  rw [row,east _ _ _ _ v,data,if_neg (by unfold endRay origin at *;omega)]

theorem pins (h l : Bool) :
    hi (value (operand h l))=h ∧ lo (value (operand h l))=l := by decide +revert

theorem panel (ss : List Slot) (h l : Bool) :
    Panel (run (row ss (operand h l)) (date ss.length)) (passed ss) h l := by
  have a := install ss (operand h l)
  have g := report a.1 a.2
  rwa [(pins h l).1,(pins h l).2] at g

theorem Panel.use {y : Row} {p h l : Bool} (g : Panel y p h l) :
    step y 1=(h ^^ (l && !p)) := by
  rw [step,g.2.1,show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide,g.1,g.2.2]
  exact (by decide : ∀p h l : Bool,localRule (p ^^ (h && l)) (p ^^ h) l=
    (h ^^ (l && !p))) _ _ _

theorem update (ss : List Slot) (h l : Bool) :
    let x := row ss (operand h l)
    run x (date ss.length) 1=(h ^^ passed ss) ∧
    run x (date ss.length+1) 1=(h ^^ (l && !passed ss)) := by
  exact ⟨(panel ss h l).2.1.trans (Bool.xor_comm _ _),(panel ss h l).use⟩

theorem test (f : Bool → Bool → Bool) (u : List (Bool × Bool)) :
    run (row (binary f u) 0) (8650*u.length+7) 0=u.all (fun (a,b) => f a b) := by
  have q := (panel (binary f u) false false).1
  rw [relation,show (binary f u).length=u.length by simp [binary],Bool.false_and,
      Bool.xor_false] at q
  exact q

theorem equality (u : List (Bool × Bool)) :
    run (row (binary (· == ·) u) 0) (date u.length) 0=true ↔
      ∀z∈u,z.1=z.2 := by
  rw [date,test,List.all_eq_true]
  simp

theorem disjoint (u : List (Bool × Bool)) :
    run (row (binary (fun a b => !(a && b)) u) 0) (date u.length) 0=true ↔
      ∀z∈u,z.1=true → z.2=false := by
  rw [date,test,List.all_eq_true]
  simp

end Rule30.Grid.Revisit.PhaseCounter.Mux
