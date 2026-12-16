import Rule30.TrackChimeFrostFlightPointTrace

/-! A direct alternating binary patch. There is no warmup
computation in the installer. The first change at site zero
will establish the clock. Empty input starts from a high at one. -/
namespace Rule30.TrackChime.Frost.Flight.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

def edge (w : Word) : Int := 2-(age w:Int)
def top (w : Word) : Int := max 0 (edge w)
def row (w : Word) : Row := fun i => decide (i=edge w ∨ (edge w≤i ∧ i≤0 ∧ i%2=0))

theorem shape (w : Word) :
    (w=[] ∧ edge w=1) ∨ (edge w≤ -2 ∧ edge w%2=0) := by
  cases w with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons b u =>
    right
    cases b <;> simp [edge,age,Snap.pack,Snap.letter] <;> omega

theorem clear (w : Word) (i : Int) (l : i<edge w ∨ top w<i) : row w i=false := by
  rw [row]
  unfold top at l
  apply decide_eq_false;omega

theorem first (w : Word) : row w (edge w)=true := decide_eq_true (.inl rfl)

theorem next (w : Word) : row w (edge w+1)=false := by
  have := shape w
  unfold row;apply decide_eq_false;omega

theorem final (w : Word) : row w (top w)=true := by
  unfold row top;apply decide_eq_true;omega

theorem bounded (w : Word) :
    Center.Edge (row w) (edge w) ∧ row w (top w)=true ∧ ∀i,top w<i → row w i=false :=
  ⟨⟨first w,fun i h => clear w i (.inl h)⟩,final w,fun i h => clear w i (.inr h)⟩

theorem left (w : Word) (t : Nat) :
    run (row w) t (edge w-↑t)=true ∧ ∀i,i<edge w-↑t → run (row w) t i=false :=
  (bounded w).1.after t

theorem right (w : Word) (t : Nat) :
    run (row w) t (top w+↑t)=true ∧ ∀i,top w+↑t<i → run (row w) t i=false := by
  induction t with
  | zero => simpa [run] using (bounded w).2
  | succ t ih =>
    rw [run]
    constructor
    · rw [Rule30.step,show top w+↑(t+1:Nat)-1=top w+t by omega,ih.1,
        ih.2 _ (by omega),ih.2 _ (by omega)];rfl
    intro i l
    rw [Rule30.step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)];rfl

end Rule30.TrackChime.Frost.Flight.Ribbon
