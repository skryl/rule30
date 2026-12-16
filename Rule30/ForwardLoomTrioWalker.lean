import Rule30.ForwardLoomTrioAlarm

/-! For both eight-rule compilers, and for both fixed interpreters,
one raw moving read per command suffices. The stationary row in
the final clause separately installs the supplied stream. -/
namespace Rule30.ForwardLoom.Trio
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Holly.Home.Nine (detector)
open DoubleRelay.Bobbin
open Track
open Spur (Bits)
set_option Elab.async false

def bits (p : CTS.Program) (w : Word) :=
  Spur.Walker.signal p w.length ((Rotor.Front.Pair.Compass.Queue.code p).row w)

def verdict (b : Bits) (answer : Prop) :=
  ((∃i,triple b i) ↔ answer) ∧
  ((∃k,read b k=none) ↔ answer) ∧
  ((∃t,detector.fires (run (Gates.row b) t)) ↔ answer)

theorem on_queue {P w : Word} (hp : 0<P.length) (a : Approaches P w) :
    Clock P w (bits (Shape.table P) (Weave.input w)) :=
  ⟨hp,a,Spur.Walker.true_bit _ _⟩

theorem verdict_of {P w : Word} {answer : Prop} (hp : 0<P.length)
    (a : Approaches P w) (e : Halts CTS.next CTS.halted (boundary P w) ↔ answer) :
    verdict (bits (Shape.table P) (Weave.input w)) answer := by
  have c := on_queue hp a
  exact ⟨c.recognized.trans e,c.iff.trans e,(Gates.latch (Gates.placed _) c).trans e⟩

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem binary :
    verdict (bits (Binary.source p) (Binary.input p s)) (Halts (Two.step p) (Two.stopped p) s) :=
  verdict_of ((Weave.Counter.Small.symbols n).program_pos _)
    (Binary.approaches p s) (Binary.correct p s)

theorem twin :
    verdict (bits (Twin.source p) (Twin.input p s)) (Halts (Two.step p) (Two.stopped p) s) :=
  verdict_of ((Twin.symbols n).program_pos _) (Twin.approaches p s) (Twin.correct p s)

theorem fixed :
    verdict (bits Fixed.source (Fixed.input p s)) (Halts (Two.step p) (Two.stopped p) s) :=
  verdict_of (List.length_pos_iff.mpr Fixed.nonempty) (Fixed.approaches p s) (Fixed.correct p s)

theorem fixedTwin :
    verdict (bits Twin.Fixed.program (Twin.Fixed.seed p s))
      (Halts (Two.step p) (Two.stopped p) s) :=
  verdict_of (List.length_pos_iff.mpr Twin.Fixed.nonempty)
    (Twin.approaches Universal.program (Universal.initial p s)) (Twin.Fixed.correct p s)

end Rule30.ForwardLoom.Trio
