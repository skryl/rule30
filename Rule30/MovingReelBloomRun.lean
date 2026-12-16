import Rule30.MovingReelBloomLane

/-!
Uniform output cadence independent of the input bits. The program
itself appears in the theorem and decoder only. Its twelve trailing
bits require no further launches.
-/
namespace Rule30.MovingReel.Bloom
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race hiding seed
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Cancel.Feedback.Cascade (Low pull splice)
open Gauge (base wire)
open Ballot (Marked)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (emit)

def out (z : Row) (i : Nat) := run z (11*i) (-127)

variable {x y z : Row} {b : Bool} {k : Nat} {u v w : Word}

theorem render (f : Ready z (field w y)) (a : Clear y) (l : k<(image w).length) :
    (image w)[k]?=some (out z k) := by
  induction w generalizing z k with
  | nil => simp [image] at l
  | cons b w ih =>
    rw [image,List.flatMap_cons] at l ⊢
    rw [field] at f
    have r := tight w a
    by_cases h : k<(emit program b).length
    · rw [List.getElem?_append_left h]
      exact symbol f r h
    rw [List.length_append] at l
    have q := ih (k:=k-(emit program b).length) (f.next r) (by unfold image;omega)
    rw [out,←run_add,ticks,
      show 11*(emit program b).length+11*(k-(emit program b).length)=11*k by omega] at q
    rw [List.getElem?_append_right (Nat.le_of_not_lt h)]
    exact q

theorem gap (a : Clear y) : run (push false y) 11=y := by
  funext j
  rw [push,show duration false=11 from rfl,(pull _ _ _).1,splice]
  split
  · rfl
  rw [short,a.weak _ (by omega)]

theorem empty (a : Clear y) (l : true∉w) : run (field w y) (11*(image w).length)=y := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have e : true≠b ∧ true∉w := by simpa using l
    rw [field,show b=false by cases b; rfl;exact (e.1 rfl).elim,
      image,List.flatMap_cons,List.length_append,Nat.mul_add,←ticks,run_add,
      show duration false=11 from rfl,gap (tight w a)]
    exact ih e.2

theorem firstSymbol (f : Ready z (field (b::w) y)) (a : Clear y) :
    z (-127)=b := by
  have q := render (k:=0) f a (by cases b <;> simp [image,emit,program])
  cases b
  · exact (Option.some.inj q).symm
  exact (Option.some.inj q).symm

theorem append (u w : Word) (y : Row) : field (u++w) y=field u (field w y) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,field,field,ih]

theorem input (f : Ready z (field (u++b::w) y)) (a : Clear y) :
    let x := run z (11*(image u).length)
    x (-127)=b ∧ Ready x (field (b::w) y) ∧
      Ready (run x (duration b)) (field w y) := by
  rw [append] at f
  have d := (f.advance (tight _ a)).1
  exact ⟨firstSymbol d a,d,d.next (tight w a)⟩

theorem prefixFree {v : Word} :
    image (false::w)≠image (true::v) := by
  intro h
  have q := congrArg List.head? h
  exact Bool.noConfusion (Option.some.inj (show some false=some true from q))

theorem injective (h : image u=image v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => cases b <;> contradiction
  | cons b u ih =>
    cases v with
    | nil => cases b <;> contradiction
    | cons c v =>
      have e : b=c := by
        cases b <;> cases c
        · rfl
        · exact (prefixFree h).elim
        · exact (prefixFree h.symm).elim
        rfl
      subst c
      rw [image,image,List.flatMap_cons,List.flatMap_cons] at h
      rw [ih (List.append_cancel_left h)]

end Rule30.MovingReel.Bloom
