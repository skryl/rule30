import Rule30.QueueDialDuplexVote

/-! Each marked input bit adds one ordinary tap stride. The schedule uses only length, the literal input age, and two additions. The projection to actual command time is proved afterwards. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Duplex
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000


def scale (w : Word) := 2051+2*(first w).toNat+2*(second w).toNat
def epoch (w : Word) := age 0 (input w)
def elapsedAt (w : Word) := 2^rank w*scale w-epoch w
def board (w : Word) : QueueVeto.FuseTrack.Trial := ⟨P,w,rank w,elapsedAt w⟩
def actual (w : Word) := elapsed (program P) (input w) (rank w)
def coefficient (w : Word) := 2*Binary.body (atRank P w (rank w)).tape+5
def turns (w : Word) := (coefficient w-scale w)/4

variable {m : Nat} {a b : Bool} {w : Word}

theorem packed (w : Word) : epoch w≤2^rank w := by
  have z := (Binary.bounds (input w)).2
  rw [Nat.pow_succ] at z
  have q : (input w).length+3≤rank w := by rw [Weave.length,rank];omega
  have f := Nat.pow_le_pow_right (by decide : 0<2) q
  rw [Nat.pow_add,show 2^3=8 by decide] at f
  have := Nat.two_pow_pos (input w).length
  unfold epoch age;omega

theorem scheduled (w : Word) : (board w).epoch+(board w).u=2^rank w*scale w := by
  apply Nat.add_sub_of_le
  exact Nat.le_trans (packed w) (Nat.le_mul_of_pos_right _ (by unfold scale;omega))

theorem physicalSum (g : Good m a b w) :
    (board w).epoch+(board w).lag=
    2052*2^rank w+a.toNat*2^(rank w+1)+b.toNat*2^(rank w+1) := by
  rw [Trial.lag,←Nat.add_assoc,scheduled,scale,(inputs g).1,(inputs g).2,
    show (board w).j=rank w from rfl,Nat.pow_succ]
  cases a <;> cases b <;> simp [Bool.toNat] <;> omega

theorem equalTime (g : Good m a (!a) w) :
    coefficient w=2053 ∧ scale w=2053 ∧ turns w=0 := by
  have e : coefficient w=2053 := by rw [coefficient,(positiveVote g).2,Track.Timing.ten_body]
  have h : scale w=2053 := by rw [scale,(inputs g).1,(inputs g).2];cases a <;> rfl
  exact ⟨e,h,by rw [turns,e,h]⟩

theorem lowTime (g : Good m a a w) : scale w+4*turns w=coefficient w ∧ 0<turns w := by
  obtain ⟨s,z⟩ := negativeVote g
  have f := (Binary.bounds (atRank P w (rank w)).tape).1
  have t := Nat.pow_le_pow_right (by decide : 0<2) s
  rw [show 2^12=4096 by decide] at t
  have r : Binary.body (atRank P w (rank w)).tape%2=1 := by
    cases e : (atRank P w (rank w)).tape with
    | nil => rw [e] at z;contradiction
    | cons u v =>
      rw [e,List.head?_cons] at z
      rw [Option.some.inj z,Binary.body,Bool.toNat_false];omega
  unfold turns coefficient scale
  rw [(inputs g).1,(inputs g).2];cases a <;> simp [Bool.toNat] <;> omega

theorem projection (g : Good m a b w) :
    scale w+4*turns w=coefficient w ∧ (turns w=0 ↔ a≠b) := by
  by_cases e : a=b
  · subst b
    exact ⟨(lowTime g).1,iff_of_false (Nat.ne_of_gt (lowTime g).2) (by simp)⟩
  have d : b=(!a) := Bool.eq_not_of_ne (Ne.symm e)
  subst b
  obtain ⟨r,y,v⟩ := equalTime g
  exact ⟨by rw [r,y,v],iff_of_true v e⟩

theorem offset (g : Good m a b w) :
    (board w).u+2^(rank w+2)*turns w=actual w := by
  have z : epoch w+(board w).u=2^rank w*scale w := scheduled w
  change _=2^rank w*coefficient w-epoch w
  rw [←(projection g).1,Nat.mul_add,Nat.pow_add,show 2^2=4 by decide,
    Nat.mul_assoc _ 4,←z]
  omega

theorem genuine (g : Good m a b w) :
    (board w).Genuine ↔ a≠b := by
  rw [Trial.certified]
  have d : live (program P) (input w) (rank w) := fun i r => moving g i (by omega)
  change live (program P) (input w) (rank w) ∧ (board w).u=actual w ↔ _
  rw [and_iff_right d,←offset g,←(projection g).2]
  have y := Nat.two_pow_pos (rank w+2)
  simp [Nat.ne_of_gt y,Nat.mul_eq_zero]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Duplex
