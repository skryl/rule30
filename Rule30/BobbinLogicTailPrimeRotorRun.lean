import Rule30.BobbinLogicTailPrimeRotor

/-!
Raw simultaneous binary digits and a separate, earlier pulse at wrap.
Both are on one orbit with the same fourteen-cell west period.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 18000

def date (a : Fin 5) : Nat := if a=4 then 1401 else 1463
def ray : Fin 5 → Nat
  | 0 => 872
  | 1 => 497
  | 2 => 578
  | 3 => 5
  | _ => 304

def value (i : Nat) := (i+11)%16
def bit (i : Nat) (a : Fin 5) :=
  if a=4 then decide (value i=0) else (value i).testBit a.val

private def roll (w a u : Nat) : Nat → Nat
  | 0 => a
  | t+1 => roll w (Horizon.masked w a (u%4)) (u >>> 2) t

private theorem rolled {x : Tape} {n w a t u : Nat} (l : 2≤w)
    (f : Window x n w a.testBit) (h : Horizon.Seen x n t u) :
    Window (steps x t) n w (roll w a u t).testBit := by
  induction t generalizing x a u with
  | zero => exact f
  | succ t ih =>
    rw [Horizon.Seen] at h
    have k := Horizon.forward f l
    rw [h.1] at k
    rw [roll,show t+1=1+t by omega,steps_add]
    exact ih k h.2

private def warm : Nat := 0x5d33a8c1cd02542bc47c88890d47a3a98e82d4fc55b58d3a6ea30da13d6a43a87f0e2abcfbaab6f9f177e31456c88bc1bcb6cd08dd894ea0665ca8ade112028fe0943dad553c2b1da85511092b1aba0eb8eb96ebe17e0da0ebece8c2b89bd239ee49ea40c64d82c172b786d7ad64742201ddd417b64e83b9882b4a19357a204069bc8675c07ee8f6c

private theorem startup : roll 1092 (bits 78) signal 1401=warm := by decide +kernel

private theorem taps : ∀i : Fin 16,∀a : Fin 5,
    probe 1092 warm 105 (signal >>> 2802) (date a-1401+9*i.val) (14*i.val+ray a)
      (bit i.val a)=true := by decide +kernel

variable {x : Tape} {n : Nat}

theorem active (h : Ready x n) (i : Nat) (a : Fin 5) :
    steps x (date a+9*i) (n+(14*i+ray a))=bit i a := by
  induction i using Nat.strongRecOn generalizing x n with
  | ind i ih =>
    by_cases l : i<16
    · obtain ⟨p,q⟩ := Horizon.Seen.split (t:=1401) (i:=105) h.seen
      have w := rolled (by decide : 2≤1092) (windows h).2 p
      rw [startup] at w
      have z := probe_ok w q (taps ⟨i,l⟩ a)
      have d : 1401≤date a := by unfold date;split <;> decide
      change steps (steps x 1401) (date a-1401+9*i) (n+(14*i+ray a))=bit i a at z
      rw [←steps_add,show 1401+(date a-1401+9*i)=date a+9*i by omega] at z
      exact z
    have e := ih (i-16) (by omega) (turn h)
    rw [←steps_add,show 144+(date a+9*(i-16))=date a+9*i by omega,
      show n+224+(14*(i-16)+ray a)=n+(14*i+ray a) by omega] at e
    rw [e,bit,bit,show value (i-16)=value i by unfold value;omega]

theorem physical (i : Nat) (a : Fin 5) :
    Rule30.run board (date a+9*i) (↑(date a)-3012-↑(ray a)-5*(i:Int))=bit i a := by
  have g := active boot i a
  rw [←run_eq] at g
  unfold atTime Cascade.frame at g
  unfold board
  rw [show ↑(date a)-(3012:Int)-↑(ray a)-5*(i:Int)=
      0+↑(date a+9*i:Nat)-↑(3012+(14*i+ray a):Nat) by omega]
  exact g

/-- Binary digits, low bit first. The four samples are simultaneous. -/
theorem count (i : Nat) (a : Fin 4) :
    Rule30.run board (1463+9*i) (-1549-↑(ray a.castSucc)-5*(i:Int)) =
      ((i+11)%16).testBit a.val := by
  have h := physical i a.castSucc
  have l : ∀z : Fin 4,z.castSucc≠(4:Fin 5) := by decide +kernel
  rw [bit,if_neg (l a),date,if_neg (l a)] at h
  exact h

/-- The wrap is high exactly 62 ticks before the four-bit zero. -/
theorem wrap (i : Nat) :
    Rule30.run board (1401+9*i) (-1915-5*(i:Int))=decide ((i+11)%16=0) :=
  physical i 4

end Field.Pair.Prime.Rotor
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
