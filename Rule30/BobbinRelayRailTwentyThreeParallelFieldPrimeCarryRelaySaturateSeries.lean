import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateStep

/-!
A finite sequence of independently programmed count transitions. One shield per table gives at least geometric growth in elapsed time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

abbrev Series (α : Type) := List (Instruction α)

def path (r : α → Bool) (p : Cascade.Point) : Series α → Tape → Tape
  | [] => id
  | w::v => fun s => w.tapeAt p r (path r (w.advance p) v s)

def finish (p : Cascade.Point) : Series α → Cascade.Point
  | [] => p
  | w::v => finish (w.advance p) v

def result (r : α → Bool) (b : Bool) : Series α → Bool
  | [] => b
  | w::v => result r (w.output r b) v

def safe (r : α → Bool) (b : Bool) : Series α → Prop
  | [] => True
  | w::v => w.valid r b ∧ safe r (w.output r b) v

variable {p : Cascade.Point} {r : α → Bool} {w : Instruction α} {u v : Series α}

theorem last (e : p.valid) (v : Series α) : (finish p v).valid := by
  induction v generalizing p with
  | nil => exact e
  | cons w v ih => exact ih (w.room p)

theorem cost (p : Cascade.Point) (v : Series α) :
    10^v.length*p.age≤(finish p v).age ∧ p.wall≤(finish p v).wall := by
  induction v generalizing p with
  | nil => simp [finish]
  | cons w v ih =>
    rw [finish,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨a,b⟩ := ih (w.advance p)
    obtain ⟨h,q⟩ := w.growth p
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) a,by omega⟩

theorem path_append (r : α → Bool) (p : Cascade.Point) (u v : Series α) (s : Tape) :
    path r p (u++v) s=path r p u (path r (finish p u) v s) := by
  induction u generalizing p with
  | nil => rfl
  | cons w u ih =>
    simp only [List.cons_append,path,finish,ih]

theorem follow (e : p.valid) (h : Cascade.AtPoint (steps x p.tick) p b (path r p u s))
    (l : safe r b u) :
    Cascade.AtPoint (steps x (finish p u).tick) (finish p u) (result r b u) s := by
  induction u generalizing b p with
  | nil => exact h
  | cons w u ih =>
    rw [path] at h
    rw [safe] at l
    have f := Instruction.walk e.1 h l.1
    rw [←steps_add,Instruction.time e w] at f
    exact ih (w.room p) f l.2

theorem continueSeen {z : Nat → Row} (e : p.valid) (h : Cascade.Seen z p b (path r p u s))
    (l : safe r b u) : Cascade.Seen z (finish p u) (result r b u) s := by
  induction u generalizing b p with
  | nil => exact h
  | cons w u ih =>
    rw [path] at h
    rw [safe] at l
    obtain ⟨y,d,q⟩ := h
    have t := d.next (168+w.lag p)
    rw [Instruction.time e w] at t
    exact ih (w.room p) ⟨_,t,Instruction.walk e.1 q l.1⟩ l.2

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
