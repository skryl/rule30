import Rule30.MovingReelHorn

/-!
All three output streams agree along the run for the two possible
marker states. The first high anywhere switches the dormant run into
the marked class.
-/
namespace Rule30.MovingReel.Horn
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade (Low)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open HiddenTile.Ivy.Fifo (Word)
open Sieve (Slot site cell push ticks slot Tip Ready field image Output one two three)
open DoubleRelay.Bobbin.Track (emit)

def Open (y : Row) := Tip y ∧ Pure y
def Live (z y : Row) := z=y ∨ Ready z y
def span (w : Word) := 11*(image w).length

variable {s : Slot} {z y x : Row} {k n : Nat} {u w : Word}

theorem Open.push (a : Open y) (s : Slot) : Open (Sieve.push s y) := by
  exact ⟨a.1.push s,fun _ l=>by rw [Sieve.push,if_neg (by omega)]⟩

theorem Open.field (a : Open y) (n : Nat) (u : Word) : Open (Sieve.field y n u) := by
  induction u generalizing n with
  | nil => exact a
  | cons _ _ ih => exact (ih _).push _

theorem Live.cell (f : Live z (push s y)) (l : k≤ticks s) (i : Nat) :
    run z k (site i)=Sieve.cell s y i k := by
  rcases f with h|h
  · exact h.symm ▸ (cold s y l).1 i
  exact (h.along l).left i

theorem Live.low (f : Live z y) : Low z y := by
  rcases f with h|h
  · rw [h];exact fun _ _=>rfl
  exact h.1

theorem Live.next (f : Live z (push s y)) (a : Open y) : Live (run z (ticks s)) y := by
  rcases f with h|h
  · rw [h]
    cases s with
    | none => exact .inl (blank a.1 a.2)
    | some i => exact .inr (first i y)
  exact .inr h.next

theorem plain (a : Open y) (h : true∉w) : run (field y n w) (span w)=y := by
  induction w generalizing n with
  | nil => rfl
  | cons b w ih =>
    have d : true≠b ∧ true∉w := by simpa using h
    have q : b=false := by cases b; rfl;exact (d.1 rfl).elim
    rw [field,span,image,List.flatMap_cons,List.length_append,Nat.mul_add,
      ←Sieve.ticks_slot n,run_add,q]
    have g := a.field (n+1) w
    rw [show slot n false=none from rfl,show ticks none=11 from rfl,blank g.1 g.2]
    exact ih d.2

theorem Live.mark (f : Live z (field y n w)) (a : Open y) (h : true∈w) :
    Ready (run z (span w)) y := by
  induction w generalizing z n with
  | nil => contradiction
  | cons b w ih =>
    rw [field] at f
    rw [span,image,List.flatMap_cons,List.length_append,Nat.mul_add,
      ←Sieve.ticks_slot n,run_add]
    rcases List.mem_cons.mp h with e|e
    · subst b
      have q : Ready (run z (ticks (slot n true))) (field y (n+1) w) := by
        rcases f with r|r
        · rw [r];exact first _ _
        exact r.next
      exact (q.advance a.1).1
    exact ih (f.next (a.field _ _)) e

theorem Live.matching (f : Live z (field y n w)) (a : Open y) (g : Ready x (field y n w))
    (l : k≤span w) : Low (run z k) (run x k) := by
  induction w generalizing z x n k with
  | nil =>
    rw [show k=0 by change k≤0 at l;omega,run,run]
    exact fun _ m=>(f.low _ m).trans (g.1 _ m).symm
  | cons b w ih =>
    rw [field] at f g
    by_cases h : k≤ticks (slot n b)
    · intro j m
      rw [←show site (5-j).toNat=j by unfold site;omega,f.cell h,(g.along h).left]
    rw [span,image,List.flatMap_cons,List.length_append,Nat.mul_add,←Sieve.ticks_slot n] at l
    rw [show k=ticks (slot n b)+(k-ticks (slot n b)) by omega,run_add,run_add]
    exact ih (f.next (a.field _ _)) g.next (by unfold span image;omega)

theorem Live.dark (f : Live z (field y n w)) (a : Open y) (l : k<span w) :
    ¬lit (run z k) := by
  have d := (Sieve.enter (a.1.field n w)).1
  have h := f.matching a d (Nat.le_of_lt l)
  rw [lit,h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)]
  exact (d.advance a.1).2 k l

theorem Live.render (f : Live z (field y n w)) (a : Open y) (l : k<(image w).length) :
    (image w)[k]?=some (one z k) ∧ Output z k (n+k) (one z k) := by
  have d := (Sieve.enter (a.1.field n w)).1
  have h (k : Nat) (g : k≤11*(image w).length) := f.matching a d g
  rw [Output,one,two,three,h (k:=11*k+5) (by omega) _ (by decide),
    h (k:=11*k+7) (by omega) _ (by decide),h (k:=11*k+9) (by omega) _ (by decide)]
  exact d.render a.1 l

end Rule30.MovingReel.Horn
