import Rule30.MovingReelSievePins

/-!
Both symbol lengths are one modulo four. Assigning the four pulse
types by the original input index therefore implements both filters
for every output index, without counting earlier high inputs.
-/
namespace Rule30.MovingReel.Sieve
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (emit)

def image (v : Word) := v.flatMap (emit program)
def field (y : Row) : Nat → Word → Row
  | _,[] => y
  | n,b::v => push (slot n b) (field y (n+1) v)

variable {v w : Word} {n k : Nat} {z y : Row} {b : Bool}

theorem Tip.field (a : Tip y) (n : Nat) (v : Word) : Tip (Sieve.field y n v) := by
  induction v generalizing n with
  | nil => exact a
  | cons b v ih => exact (ih (n+1)).push _

theorem ticks_slot (n : Nat) (b : Bool) :
    ticks (slot n b)=11*(emit program b).length := by cases b <;> rfl

theorem Ready.slot (f : Ready z (push (Sieve.slot n b) y)) (a : Tip y)
    (l : k<(emit program b).length) :
    (emit program b)[k]?=some (one z k) ∧ Output z k (n+k) (one z k) := by
  have g := f.samples a (k:=k) (by cases b <;> exact l)
  cases b
  · have e : k=0 := by change k<1 at l;omega
    subst k
    have b : one z 0=false := (Option.some.inj g.1).symm
    rw [Output,b] at g
    rw [Output,b]
    exact ⟨rfl,rfl,g.2.2⟩
  rw [Output,show posOf (Sieve.slot n true)=n%4 from rfl] at g
  rw [Output,show (n+k)%2=(n%4+k)%2 by omega,show (n+k)%4=(n%4+k)%4 by omega]
  exact g

theorem Ready.render (f : Ready z (field y n v)) (a : Tip y) (l : k<(image v).length) :
    (image v)[k]?=some (one z k) ∧ Output z k (n+k) (one z k) := by
  induction v generalizing z n k with
  | nil => simp [image] at l
  | cons b v ih =>
    rw [field] at f
    rw [image,List.flatMap_cons] at l ⊢
    have g := a.field (n+1) v
    by_cases h : k<(emit program b).length
    · rw [List.getElem?_append_left h]
      exact f.slot g h
    rw [List.length_append] at l
    rw [List.getElem?_append_right (by omega)]
    have q := ih f.next (k:=k-(emit program b).length) (by unfold image;omega)
    rw [Output,one,two,three,←run_add,←run_add,←run_add,ticks_slot,
      show 11*(emit program b).length+(11*(k-(emit program b).length)+5)=11*k+5 by omega,
      show 11*(emit program b).length+(11*(k-(emit program b).length)+7)=11*k+7 by omega,
      show 11*(emit program b).length+(11*(k-(emit program b).length)+9)=11*k+9 by omega] at q
    have p : (n+1+(k-(emit program b).length))%4=(n+k)%4 ∧
        (n+1+(k-(emit program b).length))%2=(n+k)%2 := by
      cases b <;> simp [emit,program] at * <;> omega
    rw [p.1,p.2] at q
    exact q

theorem Ready.advance (f : Ready z (field y n v)) (a : Tip y) :
    Ready (run z (11*(image v).length)) y ∧ ∀t<11*(image v).length,¬lit (run z t) := by
  induction v generalizing z n with
  | nil => exact ⟨f,by simp [image]⟩
  | cons b v ih =>
    rw [field] at f
    have p := ih f.next
    rw [image,List.flatMap_cons,List.length_append,Nat.mul_add,←ticks_slot n,run_add]
    refine ⟨p.1,?_⟩
    intro t w
    by_cases e : t<ticks (Sieve.slot n b)
    · exact f.dark (a.field (n+1) v) e
    rw [show t=ticks (Sieve.slot n b)+(t-ticks (Sieve.slot n b)) by omega,run_add]
    exact p.2 _ (by unfold image;omega)

end Rule30.MovingReel.Sieve
