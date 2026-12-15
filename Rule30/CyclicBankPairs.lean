import Rule30.CyclicBankSource

/-! Any even-length input may be supplied directly, using one
independently editable presence bit per letter. Records alternate
between high and low variants. The encoding needs no source run. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

open CTS

abbrev Pair := Bool × Bool
def bits (p : Pair) := [p.1,p.2]
def layout (p : Pair) : List Record := [⟨p.1,true⟩,⟨p.2,false⟩]
def split : List Bool → List Pair
  | [] => []
  | [a] => [(a,false)]
  | a::b::w => (a,b)::split w

theorem split.exact (w : List Bool) (e : w.length%2=0) :
    (split w).flatMap bits=w := by
  match w with
  | [] => rfl
  | [_] => simp at e
  | a::b::w =>
    simp only [List.length_cons] at e
    rw [split,List.flatMap_cons,split.exact w (by omega)]
    rfl

def compile (w : List Bool) := (split w).flatMap layout

theorem arbitraryFirst (w : List Bool) (e : w.length%2=0) :
    move (beginTape w) w.length=beginTape ((compile w).flatMap emit) := by
  let output := fun p => (layout p).flatMap emit
  have h (p : Pair) (v : List Bool) :
      move (beginTape (bits p ++ v)) (bits p).length=beginTape (v ++ output p) := by
    change move (beginTape (p.1::p.2::v)) 2=_
    rw [pair]
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  have v := sweep bits output h (split w) []
  rw [split.exact _ e,List.append_nil,List.nil_append] at v
  rw [compile,List.flatMap_assoc]
  exact v

theorem arbitrary (w : List Bool) (e : w.length%2=0) (n : Nat) :
    let r := compile w
    let t := 272*(r.length+1)+n
    let a := stream receive (seed r) 0 t
    let b := stream second (seed r) 0 t
    move (beginTape w) w.length=beginTape a ∧
    move (beginTape a) a.length=beginTape b ∧
    move (beginTape b) b.length=beginTape b := by
  dsimp only
  rw [complete,second.complete]
  exact ⟨arbitraryFirst w e,secondRound _,constantRound _⟩

/-- At the later station, arbitrary edited data bits attached to an
occupied mark select precisely the appendants of those two CTS steps. -/
theorem reprocess (s : Bank) (i : Nat) (y : Row)
    (h : ∀ j>245-272*(i:Int), y j=run (row s) 9 j) (older : List Bool) :
    let a := receive (run y (272*i))
    let b := second (run y (272*i+34))
    move (beginTape (a++older)) a.length=beginTape (older++b) := by
  obtain ⟨p,q⟩ := branch s i y h
  dsimp only
  rw [q,p]
  cases (s i).present
  · change beginTape older=beginTape (older++[])
    rw [List.append_nil]
  exact pair _ _ older

end Rule30.CyclicBank
