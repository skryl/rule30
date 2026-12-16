import Rule30.PentaParityPointer

namespace Rule30.Penta.Parity
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
set_option Elab.async false
variable {w v u : Word} {t k m n : Nat}

open Watched.Control.Seven.Edge.Sound
open RelayGate
open Rule30.Two.Feedback.Five (packet eval)

def dataAt (w : Word) (j : Nat) := run (board w) (Fold.letter j) (Fold.address w.length j)

theorem literal (u v : Word) (d : Bool) : dataAt (u++d::v) u.length=d := by
  have h := Fold.sees u (v++[true]) d true
  have a : Fold.input u (v++[true]) d true=Fold.data (u++d::v) true true := by
    simp [Fold.input,Fold.data]
  have f : Fold.nbits u (v++[true])=(u++d::v).length := by simp [Fold.nbits]
  rw [a,f] at h
  exact h

theorem launch (u v : Word) (d : Bool) :
    run (board (u++(!d)::v)) (Fold.letter u.length)=
      Recurrent.toggle (run (board (u++d::v)) (Fold.letter u.length))
        (Fold.address (u++d::v).length u.length) := by
  have h := Fold.one u (v++[true]) d true
  have a (b : Bool) : Fold.input u (v++[true]) b true=Fold.data (u++b::v) true true := by
    simp [Fold.input,Fold.data]
  have f : Fold.nbits u (v++[true])=(u++d::v).length := by simp [Fold.nbits]
  rw [a,a,f] at h
  exact h

theorem consume (u v : Word) (d : Bool) :
    after u (d::v)=false::dataAt (u++d::v) u.length::false::false::
      (bank v++(marker++bank (neg (u++d::v)))++zeros (2*count u)) := by
  rw [queue,literal,bank]
  rfl

theorem update (u v : Word) (d : Bool) :
    let w := u++d::v
    phase w (u.length+1)=(phase w u.length ^^ dataAt w u.length) := by
  have h := stored (u++[d]) v
  rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at h
  dsimp only
  rw [h,stored,literal,←bit,←bit,Fold.join]
  simp [Fold.parity]

theorem written (w : Word) :
    line source (input w) (visit w.length)=[phase w w.length] := by
  have f := stored w []
  rw [List.append_nil] at f
  rw [single,f]

theorem endCell (w : Word) :
    run (board w) (Fold.endAt w.length) (Fold.feedback w.length)=(!phase w w.length) := by
  have f := stored w []
  rw [List.append_nil] at f
  rw [f,emitted]

theorem act (u v : Word) (d : Bool) (a : (u++d::v).length%2=1) :
    halts (u++(!d)::v) ↔ ¬halts (u++d::v) := by
  rw [outcome _ (by simpa using a),outcome _ a,←bit,←bit,Fold.join,Fold.join,
    Fold.parity,Fold.parity]
  cases Fold.parity u <;> cases Fold.parity v <;> cases d <;> decide

end Rule30.Penta.Parity
