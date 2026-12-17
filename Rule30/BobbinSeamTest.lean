import Rule30.BobbinSeamRelay
import Rule30.BobbinHingeResult

/-! A fixed 01 detector test with literal data bits and a separate guard on those inputs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def firstBit (x : Word) := x.head?.getD false
def secondBit (x : Word) := (x[1]?).getD false
def accept (x : Word) := firstBit x ^^ secondBit x
def padded (x : Word) :=
  zeros (Weft.lead x.length)++input (firstBit x) (secondBit x)

theorem aligned (n j : Nat) : phase (Weft.lead n+j)=phase j := by
  apply Fin.ext
  change (Weft.lead n+j)%5=j%5
  unfold Weft.lead
  omega

theorem tracks (x : Word) (j : Nat) :
    line source (padded x) (Weft.lead x.length+j)=
      line source (input (firstBit x) (secondBit x)) j := by
  let y := input (firstBit x) (secondBit x)
  have e : line source (padded x) (Weft.lead x.length)=line source y 0 :=
    (Spool.restart y _ 0).1
  have z := Circuit.follows (aligned x.length 0) e j
  rwa [Nat.zero_add] at z

theorem issued (x : Word) :
    line source (padded x) (Weft.lead x.length+tick)=
      accept x::suffix ((firstBit x).toNat+(secondBit x).toNat) := by
  rw [tracks,observed]
  rfl

theorem answerAt (x : Word) (a : accept x=true) :
    line source (padded x) (Weft.lead x.length+tick+246)=[] := by
  have e := high (issued x |>.trans (congrArg (·::suffix _) a)) (by rw [aligned];rfl)
  have u : (firstBit x).toNat+(secondBit x).toNat=1 := by
    unfold accept at a
    cases h : firstBit x <;> cases f : secondBit x <;> simp [h,f] at a ⊢
  rw [u] at e
  exact e

def test : Hinge.Test where
  accept := accept
  input := padded
  command n := Weft.lead n+tick
  space _ := 246
  room _ := Nat.le_add_right _ _
  front x := by rw [issued];rfl
  narrow x := by
    rw [issued,List.length_cons]
    cases firstBit x <;> cases secondBit x <;> decide +kernel
  enough := answerAt
  correct x i e :=
    (choice (accept x) (issued x) (by rw [aligned];rfl)).1.mp ⟨i,e⟩

theorem installedInput (a b : Bool) (j : Nat) :
    line source (test.input [a,b]) (Weft.lead 2+j)=line source (input a b) j :=
  tracks [a,b] j

theorem starts (a b : Bool) (j : Nat) (l : j≤tick+1) :
    Hinge.active test [a,b] (Weft.lead 2+j) :=
  Hinge.before _ _ (show Weft.lead 2+j≤Weft.lead 2+tick+1 by omega)

theorem printed (a b : Bool) (j : Nat) (l : j≤tick+1) :
    Hinge.seen test [a,b] (Weft.lead 2+j) (line source (input a b) j) :=
  Hinge.read _ _ (starts _ _ _ l) (installedInput _ _ _)

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
