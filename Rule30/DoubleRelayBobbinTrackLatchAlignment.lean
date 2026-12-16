import Rule30.DoubleRelayBobbinTrackLatchPrelude
import Rule30.DoubleRelayBobbinTrackLatchWidth

/-! Two inputs for one fixed eight-rule system. Every positive
retained command is a multiple of 920. A suitable halving depth
aligns these commands at the same two specific queue states. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxRecDepth 4096

def answer (b : Bool) :=
  if b then iterateSource CTS.next (initial Pair.payload (Pair.word true)) 96
  else seed Pair.payload

def correction : Nat := 789502740778010491748937

theorem answer_weight :
    Queue.body (answer true).tape=Queue.body (answer false).tape+14*correction := by
  decide +kernel

theorem height (n : Nat) :
    ∃h,n<2^h ∧ 920 ∣ 200*(2^h-1)+280 := by
  refine ⟨6+11*n,?_,?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega))
  induction n with
  | zero => exact ⟨14,rfl⟩
  | succ n ih =>
    obtain ⟨k,e⟩ := ih
    have t := Nat.two_pow_pos (6+11*n)
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_add,show 2^11=2048 by rfl]
    exact ⟨2048*k-178,by omega⟩

theorem live_period (i : Nat) :
    iterateSource CTS.next (initial Pair.payload (Pair.word true)) (184*i)=
      initial Pair.payload (Pair.word true) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.mul_succ,Code.plus,ih,Pair.live]

variable {h d k : Nat}

def board (h d k : Nat) (b : Bool) := Weave.input (pair (2^h) d k b)
def source := table Pair.payload

theorem nonempty (x : 0<d) (l : d*(k+1)<2^h) (b : Bool) (t : Nat) :
    line source (board h d k b) t≠[] := by
  have y : pair (2^h) d k b≠[] :=
    List.length_pos_iff.mp (by rw [pair_length x l]
                               have := Nat.two_pow_pos h
                               omega)
  exact forever Pair.payload (false,pair (2^h) d k b) y t

theorem repetition (x : 0<d) (l : d*(k+1)<2^h) (b : Bool) (n : Nat) :
    iterateSource CTS.next (initial Pair.payload (pair (2^h) d k b)) (200*(2^h-1)+280+920*n)=
      answer b := by
  rw [Nat.add_assoc,Code.plus,(prepared h x l b).2]
  cases b
  · rw [show 280+920*n=200+40*(2+23*n) by omega,Code.plus,Pair.latched,cycle]
    rfl
  rw [show 280+920*n=184*(1+5*n)+96 by omega,Code.plus,live_period]
  rfl

theorem aligned (x : 0<d) (l : d*(k+1)<2^h) (b : Bool) (t : Nat)
    (y : 920∣200*(2^h-1)+280) (z : 920∣t) (p : 200*(2^h-1)+280≤t) :
    line source (board h d k b) t=(answer b).tape := by
  obtain ⟨j,u⟩ := Nat.dvd_sub z y
  rw [show t=200*(2^h-1)+280+920*j by omega]
  exact congrArg CTS.Config.tape (repetition x l b j)

theorem two_highs (x : 0<d) (l : d*(k+1)<2^h) (n : Nat) :
    2≤((machine Pair.payload).state (false,pair (2^h) d k true) n).2.length := by
  by_cases y : h≤n
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le y
    rw [Weave.Machine.advance,(prepared h x l true).1]
    exact Pair.wide i
  apply Nat.le_of_not_gt
  intro z
  have t := wide Pair.payload (false,pair (2^h) d k true) n
  have a := Nat.le_trans t (Nat.mul_le_mul_left (2^n) (show
      ((machine Pair.payload).state (false,pair (2^h) d k true) n).2.length≤1 by omega))
  rw [Nat.mul_one] at a
  change (pair (2^h) d k true).length≤_ at a
  rw [pair_length x l] at a
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show n≤h by omega)
  have c := Nat.two_pow_pos h
  omega

theorem split_answer (x : 0<d) (l : d*(k+1)<2^h) (b : Bool) :
    (∃t,Triple (initial Pair.payload (pair (2^h) d k b)) t) ↔ b=false := by
  cases b
  · exact ⟨fun _ => rfl,fun _ => ⟨_,sample _ (repetition x l false 0)⟩⟩
  refine ⟨?_,by intro;contradiction⟩
  rintro ⟨j,z⟩
  exact (quiet Pair.payload (false,pair (2^h) d k true) (two_highs x l) j z).elim

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
