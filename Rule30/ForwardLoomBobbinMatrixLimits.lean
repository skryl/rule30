import Rule30.ForwardLoomBobbinMatrixTriple

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

open Stripe (broken quiet)
open Fifo (scan turns drains)

def trial (m : Mask) (j : Nat) (v : Word) :=
  form 0 m (List.replicate (5*j) false ++ v)

theorem initial (m : Mask) (j : Nat) (v : Word) :
    scan 0 (trial m j v)=scan 0 (form 0 m v) := by
  have c : (scan 0 (bits m)).write=0 := by
    rw [show (0:Fifo.Digit)=Fifo.phase 0 from rfl,Fifo.scan.write,bits,List.length_ofFn]
    rfl
  unfold trial form
  rw [List.append_assoc,List.append_assoc,blank,blank,Fifo.scan.append,c,blank,Fifo.scan.append,c]

theorem negative (j : Nat) :
    let w := trial 8 j [true,false,false,false]
    broken (board w) ∧ ¬reader (board w) := by
  dsimp only
  rw [vertical,exactReader,Port.drains,Fifo.halt,initial]
  refine ⟨(atHead 0 8 _ (by decide)).answer.mpr (by decide),?_⟩
  rw [←advance _ 1]
  apply loop
  · rfl
  exact List.cons_ne_nil _ _

theorem positive (j : Nat) :
    let w := trial 29 j [false,true,false,false]
    quiet (board w) ∧ reader (board w) := by
  dsimp only
  rw [exactReader,Port.drains,Fifo.halt,initial]
  refine ⟨(atHead 0 29 _ (by decide)).silent (by decide),8,?_⟩
  rw [←Fifo.Chain.advance.eq]
  decide +kernel

theorem hidden (j : Nat) :
    let v := trial 8 j [false,false,false,false]
    let w := trial 8 j [true,false,false,false]
    (v.take (5*j+5)=w.take (5*j+5)) ∧ v.length=w.length ∧
    Port.drains v ∧ ¬Port.drains w := by
  dsimp only
  have h : ∀b : Bool,trial 8 j [b,false,false,false]=
      (bits 8 ++ List.replicate (5*j) false) ++ [b,false,false,false] := by
    intro b
    rw [List.append_assoc]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [h,h,show 5*j+5=(bits 8 ++ List.replicate (5*j) false).length by
      simp [bits],List.take_left,List.take_left]
  · rw [h,h];simp
  · rw [Port.drains,Fifo.halt,initial]
    exact ⟨1,rfl⟩
  exact fun p => (negative j).2 ((exactReader _).mpr p)

end Rule30.ForwardLoom.Bobbin.Matrix
