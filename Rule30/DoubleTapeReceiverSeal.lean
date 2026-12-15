import Rule30.DoubleTapeReceiverRoute
import Rule30.CompassQueueFlareShield
import Rule30.FrontPass

/-! A second stationary boundary above a waiting receiver. Once this
boundary is established, all future samples of the receiver are zero,
independently of the unbounded upper row. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
open Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def Screen (x : Row) (d t : Nat) :=
  Band x (port d+5) (18+39*↑(4+t:Nat)) 9 (shield ((4+t)%11))

set_option maxHeartbeats 2000000 in
private theorem allowed (t : Fin 11) :
    Fixed 9 (18+39*↑t.val) (shield t.val) (shield ((t.val+1)%11)) := by
  decide +revert +kernel

variable {x : Row} {d t : Nat}

theorem Screen.next (s : Screen x d t) : Screen (Rule30.step x) d (t+1) := by
  have a := Band.phase s (r:=18+39*↑((4+t)%11:Nat)) (by omega)
  have v := a.next (fixed (by decide) (allowed ⟨(4+t)%11,by omega⟩))
  dsimp only at v
  rw [show back false=0 by rfl,Int.sub_zero,Int.sub_zero,
    show ((4+t)%11+1)%11=(4+(t+1))%11 by omega] at v
  exact v.phase (by omega)

theorem Screen.run (s : Screen x d t) (k : Nat) : Screen (Rule30.run x k) d (t+k) := by
  induction k with
  | zero => exact s
  | succ k ih => exact ih.next

theorem Screen.low (s : Screen (Rule30.run x t) d t) (k : Nat) (hi : t≤11*k) :
    raw x d k=false := by
  have v := (s.run (11*k-t)).1 (port d) (by omega)
  rw [←run_add,Nat.add_sub_of_le hi,Queue.Flare.same (j:=26) (by omega)] at v
  exact v.trans (by decide)

private theorem word_eq {y : Row} {w : Nat} (h : Fits y (start d) 16 w) :
    word y (port d+5) 9=(w >>> 7) &&& 511 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show 511=Rule30.Plan.Packed.ones 9 by rfl,
    Rule30.Plan.Packed.ones_bit,Nat.testBit_shiftRight]
  by_cases hi : i<9
  · rw [decide_eq_true hi,Bool.and_true,word_bit _ _ hi,
      show port d+5+i=start d+↑(7+i:Nat) by unfold port;omega,h _ (by omega)]
  rw [decide_eq_false hi,Bool.and_false]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Screen.install {w : Nat} (s : Open x d) (off : x (port d)=false)
    (hi : t≤11) (h : Fits (Rule30.run x t) (start d) 16 w)
    (low : ∀ i<7, w.testBit i=Queue.Flare.bit (24+39*t+i))
    (check : (shield ((4+t)%11)).testBit ((w >>> 7) &&& 511)=true) :
    Screen (Rule30.run x t) d t := by
  constructor
  · intro i bound
    by_cases e : i<start d
    · rw [s.context off t hi i e]
      exact Queue.Flare.same (by unfold port;omega)
    let k := (i-start d).toNat
    have small : k<7 := by unfold k;unfold port at bound;omega
    have a := (h k (by omega)).trans (low _ small)
    rw [show start d+↑k=i by unfold k;omega] at a
    rw [a]
    exact Queue.Flare.same (by unfold port k;omega)
  rw [word_eq h]
  exact check

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
