import Rule30.CopperCadenceResume

/-! The unchanged fixed two-counter interpreter has the two blank ends required by the continuation. -/
namespace Rule30.Copper.Cadence
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (K wait seedTape extra delta)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

open scoped List
open Track.Latch (headBlock rim bank enlarge)
open Track (Alphabet Controller mark frame_left frame_right)

theorem exterior {α : Type} (a : Alphabet α) (c : Controller α) (w : List α) :
    ∃z,Track.Latch.input a c w=word z := by
  let x := enlarge a
  let m := bank a c
  have L : Track.Z 1 <+: headBlock a false m :=
    frame_left _ (Nat.le_trans (by decide : 1≤3) (Track.Latch.port_positive a false))
  have R : Track.Z 1 <:+ x.block c m .last :=
    frame_right _ (a:=x.place .last) (L:=Track.width c x.B .last) (by
      have := x.inside .last
      have := Track.width_lo c x.B (s:=.last) (by simp)
      omega)
  obtain ⟨u,l⟩:=L
  obtain ⟨v,r⟩:=R
  let y := x.tape c m (mark true w)
  refine ⟨u ++ rim a c [] ++ y ++ v,?_⟩
  unfold Track.Latch.input Track.Latch.framed Track.Latch.panel Track.Latch.body
  rw [Track.Alphabet.tape,List.flatMap_append,List.flatMap_singleton]
  change (headBlock a false m ++ rim a c []) ++ (y ++ x.block c m .last)=_
  rw [←l,←r]
  simp [word,Track.Z,List.append_assoc]

def strip (w : Word) := w.tail.dropLast

theorem recovered (z : Word) : strip (word z)=z := by
  simp [strip,word]

theorem close {α : Type} (a : Alphabet α) (c : Controller α) (w : List α) :
    word (strip (Track.Latch.input a c w))=Track.Latch.input a c w := by
  obtain ⟨z,l⟩:=exterior a c w
  rw [l,recovered]

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))
def scriptOf := strip (Track.Latch.Fixed.word p s)

theorem program : Emitter Track.Latch.Fixed.P (word (scriptOf p s))
    (Halts (Two.step p) (Two.stopped p) s) := by
  have l : word (scriptOf p s)=Track.Latch.Fixed.word p s :=
    close Track.Latch.Fixed.alphabet Track.Latch.Fixed.controller (Track.Latch.Fixed.cells p s)
  rw [l]
  exact Track.Latch.Fixed.correct p s

end Rule30.Copper.Cadence
