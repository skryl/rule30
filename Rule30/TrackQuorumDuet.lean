import Rule30.TrackQuorumTaps
import Rule30.TrackLyricWestLine
import Rule30.TrackPairReadResult

/-! A two-tick temporal word on an unshifted Queue. The family
condition says that the same rank distinguishes an input from every
longer one. The western boundary distinguishes it from shorter ones. -/
namespace Rule30.TrackQuorum.Duet
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Pulse (Word)
open TrackLyric.West (west)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def row (p : CTS.Program) (w : Word) := (Queue.code p).row w

structure Family (p : CTS.Program) where
  tape : Nat → Word
  rank : Nat → Nat
  length : ∀i j,i<j → (tape i).length<(tape j).length
  apart : ∀i j,i<j → Rightmost (row p (tape i)) (row p (tape j)) ((panel p).tap (rank i))

theorem lower (w : Word) (h : 0<w.length) : 2^(3*(w.length-1))≤body w := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    rw [List.length_cons,Nat.add_sub_cancel,body]
    by_cases z : w.length=0
    · rw [z,Nat.mul_zero,Nat.pow_zero];omega
    have g := ih (by omega)
    rw [show 3*w.length=3*(w.length-1)+3 by omega,Nat.pow_add,show 2^3=8 from rfl]
    omega

theorem ordered (p : CTS.Program) (w v : Word) (h : w.length<v.length) :
    Queue.start p v<Queue.start p w := by
  have a : body w<body v := Nat.lt_of_lt_of_le (Queue.bounded _)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) (lower v (by omega)))
  have b : Queue.launch 0 w<Queue.launch 0 v := by
    rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul];omega
  have := Nat.mul_lt_mul_of_pos_left b (show 0<(panel p).P from (panel p).e.positive _)
  unfold Queue.start Queue.stamp
  omega

def westSite (p : CTS.Program) (w : Word) (d : Int) (u : Nat) : Int :=
  let L := Queue.start p w-u
  let R := Queue.stop p+u
  L+d*(R-L+1)

theorem edge (p : CTS.Program) (v w : Word) (d : Int) (u : Nat)
    (l : Queue.start p w≤Queue.start p v) :
    run (row p v) u (westSite p w d u)=true ↔ Queue.start p w=Queue.start p v ∧ d=0 := by
  let L := Queue.start p w-u
  let R := Queue.stop p+u
  have g : 0<R-L+1 := by unfold R L Queue.start Queue.stop;omega
  change run ((Queue.code p).row v) u (L+d*(R-L+1))=true ↔ _
  constructor
  · intro h
    have lb : Queue.start p v-u≤L+d*(R-L+1) := by
      apply Int.le_of_not_gt
      intro a
      rw [(west p v u).2 _ a] at h
      contradiction
    have ub : L+d*(R-L+1)≤R := by
      apply Int.le_of_not_gt
      intro a
      have c : ∀j>Queue.stop p,((Queue.code p).row v) j=false := by
        intro j k
        rw [Queue.encoded,Queue.outside _ _ _ (.inr k)]
      have z := (Pulse.dark c u).2 (L+d*(R-L+1)-u) (by have : Queue.stop p+u=R := rfl;omega)
      rw [Ruler.frame,Int.sub_add_cancel,h] at z
      contradiction
    by_cases e : d=0
    · rw [e,Int.zero_mul] at lb
      exact ⟨by unfold L at lb;omega,e⟩
    by_cases a : d<0
    · have k := Int.mul_neg_of_neg_of_pos a g
      unfold L at *
      omega
    have k := Int.mul_le_mul_of_nonneg_right (show 1≤d by omega) (Int.le_of_lt g)
    rw [Int.one_mul] at k
    omega
  rintro ⟨a,rfl⟩
  rw [Int.zero_mul,Int.add_zero,show L=Queue.start p v-u by unfold L;rw [a]]
  exact (west p v u).1

end Rule30.TrackQuorum.Duet
