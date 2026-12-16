import Rule30.PentaParityPhase

namespace Rule30.Penta.Parity
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
set_option Elab.async false
variable {w v u : Word} {t k m n : Nat}

open Watched.Control.Seven.Edge.Sound
open RelayGate
open Rule30.Two.Feedback.Five (packet eval)

theorem bank_append (u v : Word) : bank (u++v)=bank u++bank v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [bank,ih]

def after (u v : Word) := line source (input (u++v)) (bank u).length

theorem queue (u v : Word) :
    after u v=(bank v++(marker++bank (neg (u++v))))++zeros (2*count u) := by
  have e : line source (input (u++v)) 0=bank u++(bank v++(marker++bank (neg (u++v)))) := by
    change input _=_
    rw [input,bank_append,List.append_assoc]
  have a := sweep e
  rw [Nat.zero_add,bank_out u (by decide)] at a
  exact a

def endIndex (u v : Word) := (bank u).length+(after u v).length

theorem index (u v : Word) :
    endIndex u v=start (u++v).length+2*count u := by
  rw [endIndex,queue]
  simp only [List.length_append,bank_len,zeros_len,neg,List.length_map,start,
    show marker.length=4 from rfl]
  omega

def rail (n j : Nat) := Fold.address n j+5
def phase (w : Word) (j : Nat) := run (board w) (Fold.letter j) (rail w.length j)

theorem stored (u v : Word) : phase (u++v) u.length=odd u := register u v

theorem tracker (u v : Word) :
    endIndex u v%4=2*(phase (u++v) u.length).toNat := by
  rw [stored,index,odd,start]
  by_cases h : count u%2=1
  · rw [decide_eq_true h,Bool.toNat_true];omega
  rw [decide_eq_false h,Bool.toNat_false];omega

end Rule30.Penta.Parity
