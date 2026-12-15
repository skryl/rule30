import Rule30.TwoFiveWrittenStream

/-! A literal selector on three consecutive cells and an independent
one-site sensitivity test of the newly written low bit. The selector
has a transparent setting. All five outputs are also available as
constants with the identical continuation. -/
namespace Rule30.Two.Feedback.Five.Written.Tap
open Control Recurrent Routing.Op
open Rule30.Packet

abbrev Literal := Fin 8

def word (m : Literal) (b : Bool) := 368+2*m.val+64*b.toNat

def answer (m : Literal) (b : Bool) : State :=
  [1,if b then 4 else 0,4,0,4,2,4,3][m.val]!

def override (s : State) : Literal := [3,0,5,7,2][s.val]!

theorem transparent (b : Bool) : answer 1 b=Packet.result 1 b := by
  decide +revert +kernel

theorem choose (s : State) (b : Bool) : answer (override s) b=s := by
  decide +revert +kernel

private def plans (m : Literal) (b : Bool) : Dense.Steps := [
  [(8,"31333"),(8,"33313"),(10,"33313")],
  [(10,"31333"),(9,"13333"),(10,"13333")],
  [(11,"33331"),(11,"13333"),(11,"33331")],
  [(12,"33133"),(12,"13333"),(13,"13333")],
  [(11,"31333"),(8,"13333"),(8,"13333")],
  [(12,"33133"),(13,"13333"),(13,"31333")],
  [(10,"31333"),(11,"31333"),(11,"33331")],
  [(9,"31333"),(9,"13333"),(8,"13333")],
  [(8,"31333"),(8,"33313"),(10,"33313")],
  [(11,"33313"),(8,"31333"),(8,"13333")],
  [(9,"31333"),(8,"13333"),(8,"13333")],
  [(10,"31333"),(9,"13333"),(10,"13333")],
  [(11,"31333"),(11,"13333"),(11,"33331")],
  [(8,"33331"),(10,"33313"),(12,"13333")],
  [(12,"33331"),(13,"13333"),(14,"13333")],
  [(11,"33331"),(11,"13333"),(8,"13333")]][8*b.toNat+m.val]!

private theorem checked (m : Literal) (b : Bool) :
    Five.check (answer m b) Packet.turns (plans m b) 9 (word m b)=true := by
  decide +revert +kernel

private def plansFlip (b : Bool) : Dense.Steps :=
  if b then [(10,"13333"),(9,"13333"),(10,"13333")]
  else [(11,"13333"),(8,"31333"),(8,"13333")]

private theorem flipped (b : Bool) :
    Five.check (Packet.result 1 (!b)) Packet.turns (plansFlip b) 9
      (Packet.bits 1 b ^^^ 64)=true := by decide +revert +kernel

def install (x : Row) (j : Int) (m : Literal) : Row := fun i =>
  if j+1≤i ∧ i<j+4 then m.val.testBit (i-j-1).toNat else x i

variable {x y : Row} {b : Bool}

private theorem table (m : Literal) (b : Bool) (i : Fin 9) :
    (word m b).testBit i.val=(if 1≤i.val ∧ i.val<4 then m.val.testBit (i.val-1)
      else (Packet.bits 1 b).testBit i.val) ∧
    (Packet.bits 1 b ^^^ 64).testBit i.val=
      (if i.val=6 then !(Packet.bits 1 b).testBit i.val else (Packet.bits 1 b).testBit i.val) := by
  decide +revert +kernel

theorem select (h : LeftEq x (Packet.load y)) (v : Has x 0 9 (Packet.bits 1 b))
    (m : Literal) : Held (frame (install x 0 m) 3) y (answer m b) := by
  have a : LeftEq (install x 0 m) (Packet.load y) := by
    intro i hi
    rw [install,if_neg (by omega),h _ hi]
  have u : Has (install x 0 m) 0 9 (word m b) := by
    intro i hi
    rw [(table m b ⟨i,hi⟩).1,install]
    dsimp only
    rw [v i hi,show (0+↑i-0-1:Int).toNat=i-1 by omega]
    split <;> split <;> first | rfl | omega
  exact Five.run_all (qs:=Packet.turns) (ps:=plans m b) (y:=y) Packet.safe a u (checked m b)

theorem flip (h : LeftEq x (Packet.load y)) (v : Has x 0 9 (Packet.bits 1 b)) :
    Held (frame (toggle x 6) 3) y (Packet.result 1 (!b)) := by
  have a : LeftEq (toggle x 6) (Packet.load y) := by
    intro i hi
    rw [toggle,if_neg (by omega),h _ hi]
  have u : Has (toggle x 6) 0 9 (Packet.bits 1 b ^^^ 64) := by
    intro i hi
    rw [(table 0 b ⟨i,hi⟩).2,toggle]
    dsimp only
    rw [v i hi]
    split <;> split <;> first | rfl | omega
  exact Five.run_all (qs:=Packet.turns) (ps:=plansFlip b) (y:=y) Packet.safe a u (flipped b)

end Rule30.Two.Feedback.Five.Written.Tap
