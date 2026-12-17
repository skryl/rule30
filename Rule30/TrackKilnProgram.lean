import Rule30.TrackKilnRow

/-!
The third and fourth source generations start in phase four when
the initial length is odd. Rule five now fires. Its longer appendant
adds eight genuine commands to the next pass.
-/
namespace Rule30.TrackKiln.Unit
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes
set_option Elab.async false

def stream3 (a : Bool) := Track.Shape.long (expansion a)
def thirdTape (w : Word) := (Track.thin w).flatMap stream3
def selected (w : Word) := Track.thin (Track.thin w).tail
def produced (w : Word) := (selected w).flatMap expansion
def phase (w : Word) := decide ((Track.thin w).length%2=0)
def elapsed3 (w : Word) := 20*w.length + 8*(Track.thin w).length
def elapsed4 (w : Word) := elapsed3 w + (thirdTape w).length

def highs : Word → Nat
  | [] => 0
  | a::w => a.toNat+highs w

theorem thirdLength (w : Word) :
    (thirdTape w).length=12*(Track.thin w).length+8*highs (Track.thin w) := by
  rw [thirdTape]
  generalize Track.thin w=v
  induction v with
  | nil => rfl
  | cons a v ih =>
    have e : (stream3 a).length=12+8*a.toNat := by cases a <;> rfl
    rw [List.flatMap_cons,List.length_append,e,ih,List.length_cons,highs]
    omega

theorem finalLength (w : Word) :
    (produced w).length=(selected w).length+highs (selected w) := by
  rw [produced]
  generalize selected w=v
  induction v with
  | nil => rfl
  | cons a v ih =>
    have e : (expansion a).length=1+a.toNat := by cases a <;> rfl
    rw [List.flatMap_cons,List.length_append,e,ih,List.length_cons,highs]
    omega

theorem position (w : Word) (i : Nat) : (selected w)[i]?=w[4*i+2]? := by
  rw [selected,Track.thin_tail,Track.thin_at,show 2*(2*i+1)=4*i+2 by omega]

theorem active (w : Word) (h : w.length%2=1) :
    after program w (20*w.length)=Weave.start (Track.machine program).compile
      (true,Track.thin w) := by
  rw [sourceRead,decide_eq_true h]

theorem chunks (v : Word) :
    Weave.middle (Weave.stream (Track.machine program).compile (true,v))=v.flatMap stream3 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [Weave.middle,Weave.stream,List.flatMap_cons,List.flatMap_append] at ih ⊢
    rw [ih]
    cases a <;> rfl

theorem third (w : Word) (h : w.length%2=1) :
    (after program w (elapsed3 w)).tape=thirdTape w := by
  rw [elapsed3,after,Code.plus]
  have a := active w h
  rw [after] at a
  rw [a]
  have r := Weave.middleAt (Track.machine program).compile (true,Track.thin w)
  dsimp only at r
  rw [r]
  exact chunks _

theorem fourth (w : Word) (h : w.length%2=1) :
    after program w (elapsed4 w)=
      Weave.start (Track.machine program).compile (phase w,produced w) := by
  have c : Weave.cost (Track.machine program).compile (true,Track.thin w)=
      8*(Track.thin w).length+(thirdTape w).length := by
    rw [Weave.cost,chunks]
    rfl
  have a := active w h
  rw [after] at a
  rw [elapsed4,elapsed3,Nat.add_assoc,←c,after,Code.plus,a,Weave.step,
    Weave.Machine.exactly,Track.substitute]
  rfl

theorem ruleFive (w : Word) (h : w.length%2=1) (i : Nat) (e : w[2*i]?=some true) :
    Track.Fires (source program w) 5 (20*w.length+(8*i+1)) := by
  apply Track.Fires.shift _ (active w h)
  have u := Track.Shape.first_fires program true
    ((Track.thin_at w i).trans e)
  exact u

end Rule30.TrackKiln.Unit
