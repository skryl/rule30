import Rule30.CyclicScanClipTwice

/-! The complete one-hot append appears on a single row at tick 93, also after the tick-ten one-cell intervention. Inactive blocks give 001 on those same three sites. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

open Two.Feedback Two.Feedback.Control

def pen (live : Bool) := if live then 495631 else 170973
def strip (live : Bool) (z : Bits) :=
  join 1 19 (pen live) (Five.packet (Twin.take z))
def word (x : Row) := [x (-41),x (-39),x (-45)]
def written (x : Row) := word (run x 93)
def edited (x : Row) (u : Bool) := word (run (assign x u) 83)

variable {x y : Row} {z : Bits} {live : Bool}

theorem tapTest : ∀live a b : Bool,
    let w := evolve (strip live (a,b)) 6
    [w.testBit 12,w.testBit 14,w.testBit 8]=block live b := by decide +kernel

theorem repeatStart : ∀s : Five.State, start.action s=s := by decide +kernel

theorem packet (h : Twin.Station x (tail live y) z) :
    Five.Held (after x 70 (-31))
      (Dense.load (endKeys live).tape (Shuttle.socket (wire y))) (Twin.take z) := by
  have t : (start.seq (endKeys live)).Live (after x 18 (-7)) (Shuttle.socket (wire y))
      (Twin.take z) := Twin.gather h.1 h.2
  have a := t.split.2
  rw [repeatStart,show start.cost=4 by rfl] at a
  have e (r : Row) : Recurrent.frame r 4=after r 52 (-24) := by
    funext i
    rw [Recurrent.frame,after,view]
    congr 1 <;> omega
  rw [e,Twin.combine] at a
  exact a

theorem penReady (h : Five.Held x (Dense.load (endKeys live).tape y) (Twin.take z)) :
    Has x (-19) 27 (strip live z) := by
  have t : (endKeys live).tape=pen live :: (endKeys live).tape.tail := by cases live <;> rfl
  have s := (endKeys live).safe
  rw [t,List.all_cons,Bool.and_eq_true] at s
  have l := h.base
  rw [t,Dense.load] at l
  have q : Has x (-19) 19 (pen live) := (readied (Dense.shielded s.1) l).1
  exact q.append h.data

theorem penWrites {t : Nat} (h : Twin.Station (after x t (-9)) (tail live y) z) :
    word (run x (t+76))=block live z.2 := by
  have a := penReady (live:=live) (z:=z) (y:=Shuttle.socket (wire y)) (packet h)
  rw [Twin.combine] at a
  have u := a.after (m:=15) 6 (by decide)
  have q := tapTest live z.1 z.2
  dsimp only at q
  rw [u 12 (by decide),u 14 (by decide),u 8 (by decide),after,view_run] at q
  rw [word,show t+76=t+70+6 by omega,run_add]
  exact q

theorem completed (h : Active live x y z) :
    written x=block live (!z.1) := by
  have c := ordinary (live:=live) (z:=z) (y:=tail live y) h
  have p := penWrites (t:=17) c
  cases live
  · exact p
  rw [separate] at p
  exact p

theorem accepted (h : Active true x y z) (u : Bool) : edited x u=letter u := by
  have c := socket (z:=z) (y:=tail true y) h u
  exact penWrites (live:=true) (t:=7) c

end Rule30.CyclicScan.Clip
