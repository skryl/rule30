import Rule30.TrackChimeCrossbarSeed

namespace Rule30.TrackChime.Crossbar
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Spindle (P)
open Weave (Machine State)

/-! Except for the doubly enabled input, the ten-sweep
outputs coincide. Two sweeps divide the added zero length by
four while preserving the active state, repeatedly. -/

def Safe (s : State) := ∀i,((Latch.machine P).state s i).2.length≠1

theorem back {s : State} {k : Nat}
    (l : 2^(k-1)<s.2.length) (f : Safe ((Latch.machine P).state s k)) : Safe s := by
  intro i h
  by_cases a : i<k
  · have v := Latch.wide P s i
    rw [h,Nat.mul_one] at v
    have := Nat.pow_le_pow_right (by decide : 0<2) (show i≤k-1 by omega)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [Machine.advance] at h
  exact f j h

theorem loop : (Latch.machine P).state active 2=active := by decide +kernel

theorem forever : Safe active := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | i+2 =>
      rw [Nat.add_comm,Machine.advance,loop]
      exact ih i (by omega)

theorem returns : (Latch.machine P).state (stretch active 191) 8=active :=
  by rw [sparse_eq]; decide +kernel

theorem survive (m : Nat) : Safe (stretch active (L m)) := by
  induction m with
  | zero =>
    apply back (k:=8) (by decide)
    rw [show L 0=191 from rfl,returns]
    exact forever
  | succ m ih =>
    apply back (k:=2)
    · simp only [stretch,List.length_append,Z_length]
      have := many (m+1);omega
    rw [grows,show 4=2^2 from rfl,scale,loop]
    exact ih

theorem exactLatch (m : Nat) (a b : Bool) :
    (∃i,((Latch.machine P).state (false,input m a b) i).2.length=1) ↔ a&&b := by
  constructor
  · rintro ⟨i,h⟩
    apply Classical.byContradiction
    intro d
    have s : Safe (false,input m a b) := by
      apply back (k:=10)
      · change 512<(input m a b).length
        rw [width];have := many m;omega
      rw [ten,result,if_neg d]
      exact survive m
    exact s i h
  intro d
  obtain ⟨k,e⟩ := Latch.converge P false (L m+1) (by omega)
  refine ⟨10+k,?_⟩
  rw [Machine.advance,ten,result,if_pos d,
    show stretch (false,[false]) (L m)=(false,Z (L m+1)) by
      rw [stretch,Z,Z,List.replicate_succ];rfl,e]
  rfl

theorem source (m : Nat) (a b : Bool) :
    Latch.Emitter P (input m a b) ((a&&b)=true) := by
  apply Latch.Edge.of_unit _ (exactLatch m a b)
  intro e
  have h := width m a b
  rw [e,List.length_nil] at h
  omega

end Rule30.TrackChime.Crossbar
