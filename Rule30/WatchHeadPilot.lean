import Rule30.CompassQueueBand
import Rule30.Quad.GliderCone

/-!
An odd clock alongside an ordinary carry train. The reference board
uses a period-two alternating right exterior. The actual exterior
starts with seven transition cells and a period-143 word. Its drive
into the lower half-line is identical at every tick, while its
upper cells record a completely different residue.
-/
namespace Rule30.HeadPilot
open Ruler (frame add)
open Rotor.Front.Pair.Compass
open HeadContact (Train)

def flat : Row := fun i => decide (0≤i ∧ i%2=0)

theorem tick (x : Row) (t : Nat) (j : Int) :
    frame x (t+1) j=localRule (frame x t j) (frame x t (j+1)) (frame x t (j+2)) := by
  rw [add]
  change step (frame x t) (j+1)=_
  rw [step,Int.add_sub_cancel,show j+1+1=j+2 by omega]

theorem alternating (t : Nat) (i : Int) (a : 0≤i) :
    frame flat t i=decide ((i+↑t)%2=0) := by
  induction t generalizing i with
  | zero => simp [Ruler.origin,flat,a]
  | succ t ih =>
    rw [tick,ih _ a,ih _ (by omega),ih _ (by omega)]
    by_cases z : (i+↑t)%2=0
    · rw [decide_eq_true z,decide_eq_false (show (i+1+↑t)%2≠0 by omega),
        decide_eq_true (show (i+2+↑t)%2=0 by omega),decide_eq_false (by omega)]
      rfl
    rw [decide_eq_false z,decide_eq_true (show (i+1+↑t)%2=0 by omega),
      decide_eq_false (show (i+2+↑t)%2≠0 by omega),decide_eq_true (by omega)]
    rfl

def train : Train where
  seed := flat
  site := 0
  period := 2
  active := by decide
  start := ⟨by decide,fun i a => by simp [flat,show ¬0≤i by omega]⟩
  ready := by
    intro i a
    rw [alternating _ _ a,flat,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    omega

def q : Queue.Panel where
  e := train
  i := 4
  room := (train.bounds 4).1

def tail (j : Int) :=
  (0x67ed771fce0944681cc7dbab09da122a6792:Nat).testBit ((j-7)%143).toNat

def seed : Row := fun i => if i<0 then false else
  if i<7 then (5:Nat).testBit i.toNat else tail i

def live (s : Nat) := frame seed (32*s+1)

def project (x : Row) : Row := fun i => if i<0 then x i else decide (i%2=1)

def five (x : Row) : Nat :=
  (x 7).toNat+2*(x 8).toNat+4*(x 9).toNat+8*(x 10).toNat+16*(x 11).toNat

def lookup (m : Nat) : Nat :=
  (0xa005000100002690047000c0003008b >>> (4*m)) &&& 15

def marker (x : Row) := lookup (five x)

theorem period : q.P=32 := rfl

theorem reference (s : Nat) : q.stream s=frame flat (32*s+1) := q.fromSeed s

theorem advance (s k : Nat) : frame (live s) (32*k)=live (s+k) := by
  rw [live,←add,live,show 32*s+1+32*k=32*(s+k)+1 by omega]

theorem step (s k : Nat) : frame (live s) (q.P*k)=live (s+k) := advance s k

end Rule30.HeadPilot
