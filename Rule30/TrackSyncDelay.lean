import Rule30.TrackSyncWindow

/-! No forward replay. The height and initial raw digits determine
an odd probe duration by one fixed affine formula. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500


def pickBit (h : Nat) (w : Word) := w[2^h*2]?.getD false
def address (h : Nat) := 3*index h
def start (w : Word) := Queue.launch 0 (Weave.input w)
def duration (h : Nat) (w : Word) :=
  Queue.launch (address h) (words (pickBit h w))-start w+2^address h

theorem large (h : Nat) : 3≤address h := by unfold address index;omega

variable {h : Nat} {w : Word} {b : Bool}

theorem Good.time (g : Good h w b) :
    duration h w=Unison.elapsed table (Weave.input w) (index h)+2^address h := by
  rw [duration,pickBit,g.chosen,Unison.elapsed,Unison.date]
  change Queue.launch (address h) (words b)-start w+_=Queue.launch (address h)
    (queue payload w (index h))-start w+_
  rw [g.output]

theorem Good.total (g : Good h w b) :
    start w+duration h w=Queue.launch (address h) (words b)+2^address h := by
  rw [g.time,←Nat.add_assoc,start,Unison.absolute]
  change Queue.launch (address h) (queue payload w (index h))+_=_
  rw [g.output]

theorem evenAt (h n : Nat) : 2 ∣ 2^address h*n :=
  Nat.dvd_mul_right_of_dvd
    (Nat.dvd_trans (by decide : 2∣2^1) (Nat.pow_dvd_pow 2 (by have := large h;omega))) _

theorem Good.odd (g : Good h w b) : duration h w%2=1 := by
  have e := g.total
  rw [Queue.formula,start,Queue.formula,Nat.pow_zero,Nat.one_mul] at e
  have u := evenAt h (Queue.body (words b)+1)
  have v := evenAt h 1
  rw [Nat.mul_one] at v
  have r := Queue.twice (Weave.input w)
  omega

def constant (h : Nat) (b : Bool) :=
  2^address h*(Queue.body (words b)+2)

private theorem linear (f : Bool → Nat) (l : f false≤f true) (b : Bool) :
    f b=f false+(f true-f false)*b.toNat := by
  cases b
  · simp
  rw [Bool.toNat_true,Nat.mul_one,Nat.add_sub_of_le l]

private theorem bound : Queue.body (words false)+2≤Queue.body (words true)+2 := by decide +kernel

theorem Good.affine (g : Good h w b) :
    duration h w+(Queue.body (Weave.input w)+1)=constant h false+
      (constant h true-constant h false)*b.toNat := by
  have u := g.total
  rw [start,Queue.formula,Nat.pow_zero,Nat.one_mul,Queue.formula] at u
  have d : duration h w+(Queue.body (Weave.input w)+1)=constant h b := by
    rw [constant,show Queue.body (words b)+2=Queue.body (words b)+1+1 by omega,Nat.mul_succ]
    omega
  exact d.trans (linear (constant h) (by unfold constant;exact Nat.mul_le_mul_left _ bound) b)

end Rule30.TrackSync
