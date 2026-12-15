import Rule30.TwoFeedbackFiveSerial

/-!
A dense infinite input for the five-state gate. Its k-th 57-cell band
depends on the first k+1 commands. Every 39 ticks the complete unread
left ray is exactly the dense tape of the remaining commands. Unlike
the separated literal tape, a dense initial cell may mix earlier pins.
-/
namespace Rule30.Two.Reach.First.Dense
open Feedback.Five
open Feedback.Five.Serial (Input words)
open Recurrent (frame toggle)
open Routing.Op (Pins)

def drop (f : Input) (n : Nat) : Input := fun i => f (n+i)
def need (i : Int) := ((-i).toNat+56)/57
def tape (f : Input) : Row := fun i => load (words f (need i)) Dwell.profile i
def row (f : Input) (s : State) : Row := fun i =>
  if i<0 then tape f i else if i<8 then (packet s).testBit i.toNat else false

theorem words_join (f : Input) (n m : Nat) :
    words f (n+m)=words f n++words (drop f n) m := by
  simp only [words,List.range_add,List.map_append,List.map_map,Function.comp_def]
  rfl

theorem words_length (f : Input) (n : Nat) : (words f n).length=n := by
  simp [words]

theorem initial (f : Input) (n : Nat) (y : Row) :
    Pins (tape f) (57*n) (load (words f n) y) := by
  intro i lo hi
  have l : need i≤n := by unfold need;omega
  have e := words_join f (need i) (n-need i)
  rw [show need i+(n-need i)=n by omega] at e
  rw [tape,e,Dwell.append]
  exact Dwell.fixed _ _ _ i (by rw [words_length];unfold need;omega) hi

/-- Every suffix is available immediately, with no endpoint assumption. -/
theorem load_eq (f : Input) (n : Nat) (i : Int) (hi : i<0) :
    tape f i=load (words f n) (tape (drop f n)) i := by
  have g := initial f (n+need i) Dwell.profile i (by unfold need;omega) hi
  rw [words_join,Dwell.append] at g
  have r := Dwell.preserve (words f n) (initial (drop f n) (need i) Dwell.profile)
  exact g.trans (r i (by rw [words_length];unfold need;omega) hi).symm

theorem start (f : Input) (s : State) : Held (row f s) (tape f) s := by
  refine ⟨fun _ h => if_pos h,?_⟩
  intro i h
  rw [row,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

variable {f : Input} {r : Row} {s : State}

theorem next (a : Held r (tape f) s) :
    Live r [f 0] (tape (drop f 1)) s := by
  refine ⟨?_,a.data⟩
  intro i hi
  exact (a.base i hi).trans (load_eq f 1 i hi)

theorem advance (a : Held r (tape f) s) (n : Nat) :
    Held (frame r (3*n)) (tape (drop f n)) (eval (words f n) s) := by
  have g : Live r (words f n) (tape (drop f n)) s :=
    ⟨fun i hi => (a.base i hi).trans (load_eq f n i hi),a.data⟩
  have u := g.finish
  rw [words_length] at u
  exact u

theorem visit (f : Input) (s : State) (n : Nat) :
    let z := frame (row f s) (3*n)
    z (-1)=f n ∧ Held z (tape (drop f n)) (eval (words f n) s) := by
  have u := advance (start f s) n
  exact ⟨(next u).command,u⟩

theorem launch (f : Input) (s : State) (n : Nat) :
    run (row f s) (39*n) (-18*(n:Int)-1)=f n := by
  have e := (visit f s n).1
  rw [frame,show 13*(3*n)=39*n by omega,
      show (-1:Int)-6*↑(3*n:Nat)= -18*(n:Int)-1 by omega] at e
  exact e

/-- Toggle one command in the moving frame. The entire future ray
survives and the new register is available for any later prefix. -/
theorem intervene (a : Held r (tape f) s) (k : Nat) :
    Held (frame (toggle r (-1)) (3*(k+1))) (tape (drop f (k+1)))
      (eval (words (drop f 1) k) (act (!f 0) s)) := by
  have g : Held (frame (toggle r (-1)) 3) (tape (drop f 1)) (act (!f 0) s) :=
    (next a).reverse.next
  have h := advance g k
  rw [show 3*(k+1)=3+3*k by omega,Recurrent.frame_add,
    show drop f (k+1)=drop (drop f 1) k by
      funext i;unfold drop;rw [show k+1+i=1+(k+i) by omega]]
  exact h

end Rule30.Two.Reach.First.Dense
