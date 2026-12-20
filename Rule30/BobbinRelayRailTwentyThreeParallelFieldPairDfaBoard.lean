import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairDfaStock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Starting at state zero, every script prefix has a one-cell zero indication. A finite patch of 30+1503 rays per command with blank exteriors suffices, including a final read.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Dfa
open Link

variable {x s : Tape} {n : Nat} {i : Fin 4} {p : Bits}

def blank : Tape := fun _ => false
def start (w : List Map) := Machine.Fixed.supply 0 false (script w (prefixTape [false] blank))
def extent (w : List Map) := 30+1503*w.length
def board (w : List Map) := Rec.concat (start w) (extent w) blank

theorem finite (w : List Map) : drop (board w) (extent w)=blank := Rec.tail _ _ _

theorem append (u v : List Map) : script (u++v) s=script u (script v s) := by
  induction u with
  | nil => rfl
  | cons f u ih => rw [List.cons_append,script,script,ih]

theorem here (u v : List Map) :
    let y := steps (start (u++v)) (1002*u.length)
    let j := 16+1503*u.length
    Meter.State y j (result u 0).val (false,false) ∧
    drop y j=script v (prefixTape [false] blank) := by
  rw [start,append]
  obtain ⟨h,d⟩ := Machine.Fixed.start 0 false (script u (script v (prefixTape [false] blank)))
  exact drive (i:=0) u (by decide) ⟨h.pulses,h.mark⟩ d

theorem flag (u v : List Map) :
    Meter.probe (steps (start (u++v)) (1002*u.length)) (16+1503*u.length)=
      decide ((result u 0).val=0) := by
  obtain ⟨h,d⟩ := here u v
  cases v with
  | nil => exact h.zero (by omega) (Meter.opens d)
  | cons f v =>
    rw [script] at d
    exact (step (i:=result u 0) f (by omega) h d).1

private theorem crop (w : List Map) (t : Nat) (j : Nat) (l : j<extent w) :
    steps (board w) t j=steps (start w) t j := by
  induction t generalizing j with
  | zero => exact if_pos l
  | succ t ih =>
    match j with
    | 0 => exact ih _ l
    | 1 => rw [steps,steps,push,push,ih _ l,ih 0 (by omega)]
    | j+2 => rw [steps,steps,push,push,ih _ l,ih (j+1) (by omega),ih j (by omega)]

theorem raw (u v : List Map) :
    Rule30.run (row (board (u++v))) (15+1002*u.length) (-11-501*(u.length:Int))=
      decide ((result u 0).val=0) := by
  have p : atTime (board (u++v)) (1002*u.length+15) (16+1503*u.length+10)=
      decide ((result u 0).val=0) := by
    rw [run_eq,crop _ _ _ (by rw [extent,List.length_append];omega),steps_add]
    exact flag u v
  simp only [atTime,Cascade.frame,Int.zero_add] at p
  rw [Nat.add_comm _ 15,
    show (↑(15+1002*u.length:Nat)-↑(16+1503*u.length+10:Nat):Int)= -11-501*↑u.length by omega] at p
  exact p

end Dfa

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
