import Rule30.TrackChimeFrostFlightStencilContact

/-! Every current tape, including one composed entirely of
generated data, yields the same local code at its command contact. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {w u : Word} {i n : Nat}

theorem high (g : Online.At w i (true::u) n) :
    pattern (seed w) (date i n) (site i n)=(false,false,false) := by
  have e : age w+n=4*unitAt i*(1+2*Snap.pack u) := by
    rw [g,Snap.beginTime,Snap.pack,show Snap.letter true=3 from rfl,
      Nat.mul_comm 4 (unitAt i),Nat.mul_assoc,Nat.mul_comm _ (unitAt i)]
    congr 1;omega
  have q := atDelay i
  rw [literal,(contact ..).1,(contact ..).2,e,recurrent (complement i),recurrent (complement i)]
  exact ⟨q.1,q.2.1⟩

theorem low (g : Online.At w i (false::u) n) :
    pattern (seed w) (date i n) (site i n)=(true,false,false) := by
  have e : age w+n=2*unitAt i+4*unitAt i*(1+2*Snap.pack u) := by
    rw [g,Snap.beginTime,Snap.pack,show Snap.letter false=5 from rfl,
      Nat.mul_comm 4 (unitAt i),Nat.mul_assoc,Nat.mul_comm 2 (unitAt i),
      ←Nat.mul_add,Nat.mul_comm _ (unitAt i)]
    congr 1;omega
  have q := atDelay i
  rw [literal,(contact ..).1,(contact ..).2,e,←Nat.add_assoc (delay i),
    ←Nat.add_assoc (delay i+1),recurrent (complement i),recurrent (complement i),
    complement i,complement i,q.1,q.2.1]
  exact ⟨rfl,rfl⟩

theorem empty (g : Online.At w i [] n) :
    gate (seed w) i n=true ∧ before (seed w) i n≠after (seed w) i n := by
  have e : age w+n=unitAt i := by rw [g,Snap.beginTime,Snap.pack];simp
  have z : before (seed w) i n≠after (seed w) i n := by
    rw [(contact ..).1,(contact ..).2,e,
      show delay i+1+unitAt i=delay i+unitAt i+1 by omega]
    have b := (atDelay i).2.2
    rw [changeAt] at b
    intro h
    rw [h,Bool.xor_self] at b;contradiction
  exact ⟨(fixed ..).mp (by rw [diagonal,if_neg z]),z⟩

theorem correct (g : Online.At w i u n) :
    reading (seed w) i n=u.head? := by
  cases u with
  | nil => exact (fixed ..).mpr (empty g).1
  | cons b u =>
    cases b
    · rw [reading,low g];rfl
    rw [reading,high g];rfl

theorem headBit {b : Bool} (g : Online.At w i (b::u) n) :
    before (seed w) i n=(!b) ∧ after (seed w) i n=(!b) := by
  cases b
  · exact (literal ..).mp (low g)
  exact (literal ..).mp (high g)

end Rule30.TrackChime.Frost.Flight.Stencil
