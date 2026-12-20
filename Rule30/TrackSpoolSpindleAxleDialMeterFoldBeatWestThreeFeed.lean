import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThree

/-!
The preamble consists of 114 two-cell pulses. Its four possible
words are indexed solely by the desired pair of starting digits.
A newly generated bit arrives separately on ray 15.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
open Commands (Op)
open Packet (Has)
open Rule30.Transit.West
set_option maxRecDepth 6600
set_option maxHeartbeats 3000000

def tape : List Op → Row
  | [] => wall
  | a::u => Commands.undo a (tape u)

def pulses (u q : Bool) := Register.pulses (match u,q with
  | false,false => "013332333320113001333233332011301332123311020113012330002212011313333233222103230123300022120113213002000100102312"
  | true,false  => "012221023121032313333233332011300133323322210323013332333320113013321223122103230122211102011300302002032302331122"
  | false,true  => "012221102210323013333233332011300133323322210323133332333320113001222110221032300122201113320113110202101322312312"
  | true,true   => "012221110201130001222102312103231332122312210323132221110201130001222110221032300123300022120113320211113132313012")

theorem length : ∀u q,(pulses u q).length=114 := by decide +kernel

structure Prepared (x : Row) (v : List Op) (p : Block) : Prop where
  prior : Carrier.Agree 0 x (tape v)
  value : Has x 1 p.1 p.2

def Input (x : Row) (b u q : Bool) := Prepared x (pulses u q) (15,Gates.acc (!b))

def endWord (b u q : Bool) := (pulses u q).foldl send (15,Gates.acc (!b))

variable {x : Row} {t n s : Nat} {b u q : Bool} {v : List Op} {p : Block} {a : Op}

theorem Prepared.next (h : Prepared x (a::v) p) :
    Prepared (ray x 1) v (send p a) := by
  have l := h.prior
  rw [tape] at l
  refine ⟨fun j z=>(l.after _ _ z).trans (Commands.advance_undo a _ _ z),?_⟩
  have f : Commands.pair x 0=a := by
    rw [show Commands.pair x 0=Commands.pair (Commands.undo a (tape v)) 0 by
      unfold Commands.pair;rw [l _ (by decide),l _ (by decide)],Commands.prepared,Commands.back]
  apply through _ h.value
  rw [←f]
  intro i hi
  have e : ∀a b,(pulse (a,b)).testBit 0=a ∧ (pulse (a,b)).testBit 1=b := by decide
  match i with
  | 0 => exact (e (x (-1)) (x 0)).1
  | 1 => exact (e (x (-1)) (x 0)).2

theorem Prepared.run (h : Prepared x v p) : Prepared (ray x v.length) [] (v.foldl send p) := by
  induction v generalizing x p with
  | nil => rwa [List.length_nil,List.foldl_nil,show ray x 0=x by funext i;simp [ray,Rule30.run]]
  | cons a v ih =>
    rw [List.foldl_cons,List.length_cons,show v.length+1=1+v.length by omega,Carrier.add]
    exact ih h.next

theorem Input.ready (h : Input x b u q) :
    Prepared (ray x 114) [] (endWord b u q) := by
  have e := Prepared.run h
  rwa [length] at e

theorem rewindTail (h : Tail (ray x s) n (t+s)) : Tail x (n+s) t := by
  induction s generalizing x t with
  | zero => rwa [show ray x 0=x by funext i;simp [ray,Rule30.run]] at h
  | succ s ih =>
    rw [show s+1=1+s by omega,Carrier.add,show t+(1+s)=t+1+s by omega] at h
    exact rewindOne (ih h)

theorem Input.tail (h : Input (ray x t) b u q) (a : 3∣t) (j : Int)
    (l : j≤ -(↑(36*(t+114):Nat):Int)) : x j=wall j := by
  have g := h.ready.prior
  rw [←Carrier.add,tape] at g
  have f : Tail (ray x (t+114)) 0 (0+(t+114)) := by
    intro k _
    rw [edge,fixed (by omega)]
    exact g _ (by omega)
  have z := rewindTail f (-j).toNat (by omega)
  simp only [edge,ray,Rule30.run,Int.natCast_zero,Int.sub_zero,show -(↑(-j).toNat:Int)=j by omega] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
