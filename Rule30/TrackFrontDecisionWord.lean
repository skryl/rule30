import Rule30.TrackFrontDecisionTree
import Rule30.TrackFrontDecisionCheck

namespace Rule30.TrackFront.Decision
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseTrack.Splice (pack cover drive)
open Center.Reverse (word short)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 480000

open QueueVeto.FuseTrack.Splice (left right read eval)

def suffix (x : Row) (a : Int) : Fin 8 := ⟨word x (a+1) 3,short ..⟩
def base (p : Int) : Fin 143 := ⟨(p%143).toNat,by omega⟩
def code (x : Row) (a : Int) (j : Nat) := x (a+↑j)
def tail (x : Row) (a : Int) (j : Nat) := code x a (4+j)
def measure (x : Row) (q a : Int) :=
  readRank 13 (root (q+a) (suffix x a).val) (tail x a)

variable {x : Row} {a b q p : Int} {n w z : Nat}

theorem residue (p : Int) : (↑(base p).val:Int)=p%143 := by unfold base;dsimp;omega

theorem payment (x : Row) (a : Int) (h : p%143=(q+a)%143) :
    (↑(charge p (suffix x a).val):Int)=mark x q a := by
  unfold charge suffix mark rate
  dsimp only
  rw [Center.word_bit _ _ (show 0<3 by decide),Center.word_bit _ _ (show 1<3 by decide),
    Center.word_bit _ _ (show 2<3 by decide),show a+1+↑(0:Nat)=a+1 by omega,
    show a+1+↑(1:Nat)=a+2 by omega,show a+1+↑(2:Nat)=a+3 by omega]
  unfold cost
  rw [h]

theorem firstFour (h : Spot x q a) (e : p%143=(q+a)%143) :
    Prefix (code x a) 4 (pack (!bit p).toNat 1 (suffix x a).val) := by
  intro j l
  by_cases u : j<1
  · rw [left u,show j=0 by omega,code,Int.natCast_zero,Int.add_zero,
      Bool.eq_not_of_ne h.2,same e]
    cases bit (q+a) <;> decide
  rw [right (by omega)]
  unfold suffix code;dsimp only
  rw [Center.word_bit _ _ (by omega)]
  congr 1;omega

theorem setup (x : Row) (q a : Int) :
    verify (base (q+a)).val (suffix x a).val :=
  checked (base (q+a)) (suffix x a)

theorem ceiling (x : Row) (q a : Int) : measure x q a≤99 := by
  have e := setup x q a
  unfold verify at e
  rw [residue] at e
  unfold root charge cost at e
  rw [Int.emod_emod] at e
  exact Nat.le_trans (bounded e.2) e.1

theorem crop (h : Prefix (code x a) n w) (u : z≤n) :
    word x a z=w%2^z := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases l : i<z
  · rw [decide_eq_true l,Bool.true_and,Center.word_bit _ _ l]
    exact h i (by omega)
  rw [decide_eq_false l,Bool.false_and]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.TrackFront.Decision
