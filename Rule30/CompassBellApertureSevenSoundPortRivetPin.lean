import Rule30.CompassBellApertureSevenSoundPortRivetReefVertical
import Rule30.CanalBallotGateMatch
import Rule30.WatchHeadCanalFit

/-! A single-cell aperture with arbitrary data at every higher
site. Track a moving word of known bits. An OR is known as soon
as either input is a known high, or both inputs are known. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Pin

def nextMask (v m : Nat) :=
  let a:=m >>> 1
  let b:=m >>> 2
  m &&& ((a &&& b) ||| ((v >>> 1) &&& a) ||| ((v >>> 2) &&& b))

def follow (v m : Nat) : Nat → Nat × Nat
  | 0 => (v,m)
  | n+1 => follow (Plan.Packed.update 1 v) (nextMask v m) n

def Known (x : Row) (d : Int) (v m : Nat) :=
  ∀i : Nat,m.testBit i=true → v.testBit i=x (d+↑i)

variable {x : Row} {d : Int} {v m n : Nat}

theorem forced (a b c u y z p q r : Bool) (g : p=true → a=u)
    (h : q=true → b=y) (k : r=true → c=z)
    (e : (p && ((q && r) || (b && q) || (c && r)))=true) :
    localRule a b c=localRule u y z := by
  revert a b c u y z p q r
  decide +kernel

theorem Known.next (h : Known x d v m) :
    Known (Rule30.step x) (d+1) (Plan.Packed.update 1 v) (nextMask v m) := by
  intro i l
  simp only [nextMask,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight] at l
  rw [Plan.Packed.update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,Rule30.step,show d+1+↑i-1=d+↑i by omega,
    show d+1+↑i+1=d+↑(2+i:Nat) by omega,show d+1+↑i=d+↑(1+i:Nat) by omega]
  exact forced _ _ _ _ _ _ _ _ _ (h i) (h (1+i)) (h (2+i)) l

theorem Known.advance (h : Known x d v m) (t : Nat) :
    Known (run x t) (d+↑t) (follow v m t).1 (follow v m t).2 := by
  induction t generalizing x d v m with
  | zero => simpa [follow,run] using h
  | succ t ih =>
    rw [follow,show d+↑(t+1:Nat)=d+1+↑t by omega,show t+1=1+t by omega,run_add]
    exact ih h.next

theorem HasKnown (h : Has x d n v) : Known x d v (2^n-1) := by
  intro i l
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at l
  exact h i l

end Pin

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
