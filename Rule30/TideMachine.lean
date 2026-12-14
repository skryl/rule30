import Rule30.TideNor
import Rule30.Simulation
import Rule30.Plan.Packed

/-!
A finite-word transition system. Prepend two material bits to the
current word, update the packed integer, then cancel the matching
prefix. The word contains six explicit blank guards after its final
one. Their only purpose is to guarantee a mismatch in finite time.
-/
namespace Rule30.Tide

open Plan.Packed (pack pack_bit)
open Rating (Fits update miss)

structure State where
  age : Nat
  mark : Int
  size : Nat
  bits : Nat
deriving DecidableEq, Repr

def State.row (s : State) : Row := fun k =>
  if k<s.mark then substrate s.age k else s.bits.testBit (k-s.mark).toNat

def State.advance (s : State) : State :=
  let u := phase s.age s.mark
  let y := update u s.bits
  let k := miss u y 0 (s.size+2)
  ⟨s.age+1,s.mark-1+↑k,s.size+2-k,y >>> k⟩

namespace Board

variable (s : Board) (t : Nat)

def view : State :=
  ⟨t,s.pos t,(s.width t).toNat,
   pack (fun k => run s.x t (s.pos t+↑k)) (s.width t).toNat⟩

theorem readBit (k : Nat) :
    (s.view t).bits.testBit k=run s.x t (s.pos t+↑k) := by
  simp only [view,pack_bit]
  by_cases l : k<(s.width t).toNat
  · rw [decide_eq_true l,Bool.true_and]
  rw [decide_eq_false l,Bool.false_and,s.zeroes t _ (by unfold width at l;omega)]

theorem displays : (s.view t).row=run s.x t := by
  funext i
  unfold State.row
  change (if i<s.pos t then substrate t i else
    (s.view t).bits.testBit (i-s.pos t).toNat)=_
  split
  next p => exact ((s.cut t).before i p).symm
  next p => rw [s.readBit,show s.pos t+↑(i-s.pos t).toNat=i by omega]

def fresh := update (phase t (s.pos t)) (s.view t).bits
def skipCount := miss (phase t (s.pos t)) (s.fresh t) 0 ((s.width t).toNat+2)

theorem fits (w : Nat) : Fits (run s.x t) (s.pos t) w (s.view t).bits :=
  fun k _ => (s.readBit t k).symm

theorem freshBit (k : Nat) :
    (s.fresh t).testBit k=run s.x (t+1) (s.pos t-1+↑k) :=
  (((s.fits t (k+1)).image (s.cut t)) k (by omega)).symm

private theorem finds {u v r n k : Nat}
    (a : r≤k) (b : k<r+n) (d : v.testBit k≠ink (u+31+10*k)) :
    miss u v r n < r+n := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [miss]
    split
    next agree =>
      have m : r≠k := by rintro rfl; contradiction
      have := ih (r:=r+1) (by omega) (by omega)
      omega
    omega

theorem offset :
    s.pos (t+1)=s.pos t-1+↑(s.skipCount t) := by
  have d := (s.cut (t+1)).different
  have a := s.speed t
  have b := (s.bounds (t+1)).2
  let k := (s.pos (t+1)-(s.pos t-1)).toNat
  have e : s.pos (t+1)=s.pos t-1+↑k := by unfold k;omega
  have z : k<(s.width t).toNat+2 := by unfold width at *;omega
  rw [e,substrate,Rating.relative,reduced,←s.freshBit] at d
  have p := ((s.fits t ((s.width t).toNat+2)).image (s.cut t))
  exact p.locate (s.cut (t+1)) 0 _ (by simpa using a)
    (by simp) (finds (Nat.zero_le k) (by simpa using z) d)

theorem amount :
    (s.width (t+1)).toNat=(s.width t).toNat+2-s.skipCount t := by
  have := s.offset t
  have a := (s.bounds t).2
  unfold width at *
  omega

theorem shifted :
    (s.view (t+1)).bits=s.fresh t >>> s.skipCount t := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight,s.readBit,s.freshBit,s.offset]
  congr 1
  omega

theorem one : (s.view t).advance=s.view (t+1) := by
  change State.mk (t+1) (s.pos t-1+↑(s.skipCount t)) ((s.width t).toNat+2-s.skipCount t)
      (s.fresh t >>> s.skipCount t) =
    State.mk (t+1) (s.pos (t+1)) (s.width (t+1)).toNat (s.view (t+1)).bits
  rw [s.amount,s.shifted,s.offset]

theorem invariant (n : Nat) :
    iterateSource State.advance (s.view t) n=s.view (t+n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [iterateSource,s.one,ih,show t+1+n=t+(n+1) by omega]

theorem full (n : Nat) :
    (iterateSource State.advance (s.view t) n).row=run (run s.x t) n := by
  rw [s.invariant,s.displays,run_add]

end Board
end Rule30.Tide
