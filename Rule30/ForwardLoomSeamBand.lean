import Rule30.WatchEncoding
import Rule30.WatchStore
import Rule30.ForwardLoomSeamFirst

/-! Certificate checker for a stationary register with unrestricted
high digits. The rail is a finite initial strip. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

abbrev Bag := List Nat
abbrev ListCheck := List (Bool × Bag)
def cell (cs : Word) (x : Nat) := build (tape cs) x
def inside (s : Bag) (x : Nat) := x%8192∈s
def fits (a b : Bag) (c : Bool) := a.all fun v =>
  (c || !v.testBit 0) && b.contains (tick c v%8192) &&
    b.contains (tick c (v+8192)%8192)

def check : Bag → ListCheck → Bool
  | _,[] => true
  | a,(c,b)::t => fits a b c && check b t
def last : Bag → ListCheck → Bag
  | a,[] => a
  | _,(_,b)::t => last b t

theorem send {a b : Bag} {x : Nat} {c : Bool} (f : fits a b c=true) (h : inside a x) :
    inside b (tick c x) ∧ (c=false → x.testBit 0=false) := by
  obtain ⟨u,v,w⟩ : (c=true ∨ (x%8192).testBit 0=false) ∧
      tick c (x%8192)%8192∈b ∧ tick c (x%8192+8192)%8192∈b := by
    have m := List.all_eq_true.mp f _ h
    simpa only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.contains_iff_mem,and_assoc] using m
  constructor
  · rw [inside,show 8192=2^13 by decide,((initial x 14).tick c).clip]
    rcases (show x%2^14=x%8192 ∨ x%2^14=x%8192+8192 by omega) with r|r
    · rw [r];exact v
    rw [r];exact w
  intro r
  rw [initial x 13 0 (by decide)]
  exact u.resolve_left (by simp [r])

theorem uniform {a : Bag} {x : Nat} (h : inside a x) (l : ListCheck)
    (f : check a l=true) :
    ∃y,inside (last a l) y ∧ ∀cs : Word,
      Gap (cell (l.map Prod.fst++cs) x) l.length (cell cs y) := by
  induction l generalizing a x with
  | nil => exact ⟨x,h,fun _ => Gap.refl _⟩
  | cons e l ih =>
    obtain ⟨c,b⟩ := e
    rw [check,Bool.and_eq_true] at f
    obtain ⟨u,v⟩ := send f.1 h
    obtain ⟨y,g,e⟩ := ih u f.2
    rw [List.length_cons,Nat.add_comm]
    exact ⟨y,g,fun cs =>
      (Gap.single (tape (l.map Prod.fst++cs)) c x v).trans (e cs)⟩

end Rule30.ForwardLoom.Seam
