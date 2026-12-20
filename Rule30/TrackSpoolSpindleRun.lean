import Rule30.TrackSpoolSpindleCycle

/-!
One ordinary Rule 30 orbit alternates literal eight-cell letters
and twelve-cell records with no bound on the number of cycles.
All steps reuse the previous output. This wire repeats one symbol.
Changing that symbol for a complete queued word needs an additional
interface.
-/
namespace Rule30.TrackSpool.Spindle
open HiddenTile (Strip)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)

def axis (j : Int) (n : Nat) := j-24*↑n
def Live (x : Row) (j : Int) (b : Bool) := Ready x j ∧ X x j b
def stream (x : Row) (j : Int) (b : Bool) : Row :=
  prepare (fun i => if i<j+8 then (letter b).testBit (i-j).toNat else x i) j

variable {x : Row} {j : Int} {b : Bool}

theorem fixed (x : Row) (j : Int) (b : Bool) :
    Live (stream x j b) j b ∧
    (∀i,i<j → stream x j b i=tile (j-1-i).toNat) ∧
    (∀i,j+8≤i → stream x j b i=x i) := by
  refine ⟨⟨loaded _ j,?_⟩,?_,?_⟩
  · intro i l
    rw [stream,prepare,if_neg (by omega),if_pos (by omega),
      show (j+↑i-j).toNat=i by omega]
  · intro i l
    rw [stream,prepare,if_pos l]
  intro i l
  rw [stream,prepare,if_neg (by omega),if_neg (by omega)]

theorem Live.step (h : Live x j b) :
    Y (frame x 7) (j-14) b ∧ Live (frame x 14) (j-24) b := by
  obtain ⟨u,v⟩ := both h.2 h.1.first
  exact ⟨u,h.1.again h.2,v⟩

theorem Live.run (h : Live x j b) (n : Nat) :
    Live (frame x (14*n)) (axis j n) b := by
  induction n with
  | zero => simpa [axis,Ruler.origin] using h
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add,show axis j (n+1)=axis j n-24 by unfold axis;omega]
    exact ih.step.2

theorem Live.bytes (h : Live x j b) (n : Nat) :
    X (frame x (14*n)) (axis j n) b ∧
    Y (frame x (14*n+7)) (axis j n-14) b ∧
    X (frame x (14*n+14)) (axis j n-24) b := by
  have a := h.run n
  rw [Ruler.add _ _ 7,Ruler.add _ _ 14]
  exact ⟨a.2,a.step.1,a.step.2.2⟩

theorem Live.actions (h : Live x j b) (P : Word) (n : Nat) :
    let y := paper (frame x (14*n)) (axis j n) 8
    let z := paper (frame x (14*n+7)) (axis j n-14) 12
    let w := paper (frame x (14*n+14)) (axis j n-24) 8
    y=input b ∧ z=output b ∧ w=input b ∧
    z=Code.emit (p:=Track.Shape.table P) (Weave.slot false) y ∧
    w=Code.emit (p:=Track.Shape.table P) (Weave.slot false) z := by
  obtain ⟨a,l,g⟩ := h.bytes n
  dsimp only
  rw [a.literal,l.literal,g.literal,(maps P b).1,(maps P b).2]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Live.travel (h : Live x j b) (n : Nat) :
    Rule30.run x (14*n) (j-10*↑n+6)=b ∧
    Rule30.run x (14*n) (j-10*↑n+7)=(!b) ∧
    Rule30.run x (14*n+7) (j-10*↑n+1)=b ∧
    Rule30.run x (14*n+7) (j-10*↑n+2)=(!b) := by
  obtain ⟨a,c,_⟩ := h.bytes n
  have h1 := a 6 (by decide)
  have h2 := a 7 (by decide)
  have h3 := c 8 (by decide)
  have h4 := c 9 (by decide)
  simp only [frame,axis] at h1 h2 h3 h4
  rw [show j-10*↑n+6=j-24*↑n+↑(6:Nat)+↑(14*n:Nat) by omega,h1,
    show j-10*↑n+7=j-24*↑n+↑(7:Nat)+↑(14*n:Nat) by omega,h2,
    show j-10*↑n+1=j-24*↑n-14+↑(8:Nat)+↑(14*n+7:Nat) by omega,h3,
    show j-10*↑n+2=j-24*↑n-14+↑(9:Nat)+↑(14*n+7:Nat) by omega,h4]
  cases b <;> decide

end Rule30.TrackSpool.Spindle
