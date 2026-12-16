import Rule30.PentaParityGate

namespace Rule30.Penta.Parity
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
set_option Elab.async false
variable {w v u : Word} {t k m n : Nat}

open Watched.Control.Seven.Edge.Sound
open RelayGate
open Rule30.Two.Feedback.Five (packet eval)

theorem label (s : Rule30.Two.Feedback.Five.State) (h : Fold.holds true s=true) :
    (packet s).testBit 4=Fold.on true s :=
  (show ∀q : Rule30.Two.Feedback.Five.State, Fold.holds true q=true →
    (packet q).testBit 4=Fold.on true q by decide +kernel) s h

theorem active (w : Word) :
    (packet (eval (Fold.body w) (initial true))).testBit 4=odd w := by
  have f := Fold.scan true w (Fold.start true) rfl
  rw [Fold.body,Rule30.Two.Feedback.Five.compose,Fold.entry,label _ f.1,f.2,bit]
  simp [Fold.on,Fold.start]

theorem split (w v : Word) :
    Fold.script (w++v) true=Fold.body w++(Fold.stream v++[true]) := by
  simp [Fold.script,Fold.body,Fold.stream,List.flatMap_append,List.append_assoc]

theorem register (u v : Word) :
    let n := (u++v).length
    let t := Fold.letter u.length
    run (board (u++v)) t (Fold.address n u.length+5)=odd u := by
  have q := Fold.prepared (u++v) true true
  have l := Fold.size (u++v) true
  rw [split] at q l
  have z := (RelayGate.launch q l).data 4 (by decide)
  rw [Fold.span,(Fold.geometry _).1,Fold.contact,active] at z
  dsimp only
  rw [layout]
  unfold RelayGate.board at z
  refine Eq.trans ?_ z.symm
  congr 1
  · unfold Fold.letter Fold.depth;omega
  unfold Fold.address Fold.total Fold.depth zero port stage shift ticks Shell.base Shell.distance
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.site
  omega

end Rule30.Penta.Parity
