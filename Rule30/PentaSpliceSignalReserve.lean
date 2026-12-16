import Rule30.PentaSpliceSignalResume

/-! A diagnostic installation with four passes. This leaves
two passes even after a change to the last possible fresh offer.
Only the intervention experiment ever writes to the evolving row. -/
namespace Rule30.Penta.Splice.Signal.Fork
open Chime
open CTS (Config halted)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false
variable {u : Source} {d c : Bool} {i : Nat}

def twice (u : Source) : Source where
  tape := u.tape
  r := 2*u.r
  loop := ⟨Nat.mul_pos (by decide) u.loop.1,by
    intro i _
    rw [show i+2*u.r=i+u.r+u.r by omega,u.loop.2 _ (Nat.zero_le _),
        u.loop.2 _ (Nat.zero_le _)]⟩
  test := u.test

theorem previous (h : u.Clear d i) :
    post u i (bit u i || u.tape.stateAt d i)=u.atStep d (2*(i+1)) := by
  rw [show 2*(i+1)=2*i+1+1 by omega,Chime.Source.nextAt,Chime.Source.nextAt,
      u.reached d i h,u.pairStep,post]
  change _=if u.test (mode u i,bit u i || u.tape.stateAt d i) then _ else _
  split <;> rfl

theorem normal (u : Source) (d : Bool) :
    Column.detects (row (twice u) d) ↔ Halts CTS.next halted (u.start d) := by
  rw [detects,Chime.Source.empties,Chime.Source.empties]
  rfl

theorem intervention (h : u.Clear d i) (l : i<2*u.r) :
    (∃v,Pin.Passage.pair (movie (twice u) d i) v) ↔
      Halts CTS.next halted (post u i (changed u d i)) := by
  have q : (twice u).Clear d i := h
  have z : i<2*(twice u).r := by simp only [twice];omega
  rw [flipped q z]
  exact Fork.exact (n:=2*(twice u).r) h (by simp only [twice];omega) _

theorem read (h : u.Clear d i) (l : i<2*u.r) :
    let x := row (twice u) d
    let j := spot (twice u) i
    let t := 195*i+13
    (u.atStep d (2*i)).tape.head?=some (run x (195*i) (j+7)) ∧
    (u.atStep d (2*i+1)).tape.head?=some (run x (195*i+1) (j+6)) ∧
    post u i (run x t (j-4))=u.atStep d (2*(i+1)) ∧
    (Column.detects x ↔ Halts CTS.next halted (u.start d)) ∧
    ((∃v,Pin.Passage.pair (Pin.Passage.movie x t (j-4)) v) ↔
      Halts CTS.next halted (post u i (!run x t (j-4)))) := by
  have q : (twice u).Clear d i := h
  have z : i<2*(twice u).r := by simp only [twice];omega
  have b := heads q (Nat.le_of_lt z)
  rw [Chime.Source.nextAt,(twice u).reached d i q,((twice u).head d i).1,
    ((twice u).head d i).2] at b
  dsimp only
  rw [Chime.Source.nextAt,u.reached d i h,(u.head d i).1,(u.head d i).2,
    (trace q z).2.2.1]
  exact ⟨b.1,b.2,previous h,normal u d,intervention h l⟩

end Rule30.Penta.Splice.Signal.Fork
