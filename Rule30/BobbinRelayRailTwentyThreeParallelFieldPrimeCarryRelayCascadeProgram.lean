import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeAdvance

/-!
Iterate independently programmed arithmetic and destructive zero
tests. The number of stages may be arbitrarily large but finite.
The shield causes at least geometric growth in physical time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

def Point.valid (p : Point) := 2≤p.wall ∧ 1≤p.age
def Point.tick (p : Point) := 12*p.age-2
def Point.site (p : Point) : Int := ↑p.tick-↑p.wall

def path (r : α → Bool) (p : Point) : Program α → Tape → Tape
  | [] => id
  | w::v => fun s => p.step r w (path r (p.advance w) v s)

def finish (p : Point) : Program α → Point
  | [] => p
  | w::v => finish (p.advance w) v

def result (r : α → Bool) (b : Bool) : Program α → Bool
  | [] => b
  | w::v => result r (output r b w) v

def safe (r : α → Bool) (b : Bool) : Program α → Prop
  | [] => True
  | w::v => legal r b w ∧ safe r (output r b w) v

variable {p : Point} {r : α → Bool} {w : Block α} {u v : Program α}

theorem Point.after (p : Point) (w : Block α) : (p.advance w).valid :=
  ⟨p.room _,by rw [(p.growth w).1];omega⟩

theorem Point.time (e : p.valid) (w : Block α) :
    p.tick+(168+p.lag w)=(p.advance w).tick := by
  have l := e.2
  have g := (p.growth w).1
  unfold tick lag;omega

theorem Point.last (e : p.valid) (v : Program α) : (finish p v).valid := by
  induction v generalizing p with
  | nil => exact e
  | cons w v ih => exact ih (p.after w)

theorem Point.cost (p : Point) (v : Program α) :
    10^v.length*p.age≤(finish p v).age ∧ p.wall≤(finish p v).wall := by
  induction v generalizing p with
  | nil => simp [finish]
  | cons w v ih =>
    rw [finish,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨a,b⟩ := ih (p.advance w)
    obtain ⟨h,q⟩ := p.growth w
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) a,by omega⟩

theorem path_append (r : α → Bool) (p : Point) (u v : Program α) (s : Tape) :
    path r p (u++v) s=path r p u (path r (finish p u) v s) := by
  induction u generalizing p with
  | nil => rfl
  | cons w u ih =>
    simp only [List.cons_append,path,finish,ih]

theorem safe_append (r : α → Bool) (b : Bool) (u v : Program α) :
    safe r b (u++v) ↔ safe r b u ∧ safe r (result r b u) v := by
  induction u generalizing b with
  | nil => simp [safe,result]
  | cons w u ih =>
    rw [List.cons_append,safe,safe,result,ih,and_assoc]

theorem AtPoint.follow (e : p.valid) (h : AtPoint (steps x p.tick) p b (path r p u s))
    (l : safe r b u) :
    AtPoint (steps x (finish p u).tick) (finish p u) (result r b u) s := by
  induction u generalizing b p with
  | nil => exact h
  | cons w u ih =>
    rw [path] at h
    rw [safe] at l
    have f := h.walk e.1 l.1
    rw [←steps_add,Point.time e w] at f
    exact ih (p.after w) f l.2

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
