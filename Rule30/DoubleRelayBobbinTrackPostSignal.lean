import Rule30.DoubleRelayBobbinTrackPostListen

/-! All reports are made on the same stationary column as the input
to the decoder. An external computation on a finite prefix decides
whether its final reading is an authenticated positive receipt. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope
open TrackChime.Courier
open HiddenTile.Ivy.Fifo (Word)
open TrackTriplet (stream init)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {P w : Word} {H : Prop} {s u : Nat → Bool} {n : Nat}

def listening (P w : Word) (s : Nat → Bool) (n : Nat) :=
  (List.range n).any (fun m=>decide (predict P w s n m=some n))

def signal (P w : Word) (s : Nat → Bool) (n : Nat) := listening P w s n && s n

theorem before (P w : Word) (o : ∀i<n,s i=u i) : listening P w s n=listening P w u n := by
  unfold listening predict appointment
  rw [limited P w o]

theorem causal (P w : Word) (o : ∀i≤n,s i=u i) : signal P w s n=signal P w u n := by
  rw [signal,before P w (fun i l=>o i (Nat.le_of_lt l)),o n (Nat.le_refl _),signal]

variable (h : Latch.Emitter P w H)

theorem listens (a : Samples h n s) :
    listening P w s n=true ↔ ∃m,(log h m).receipt=n := by
  simp only [listening,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨m,_,b⟩
    rw [predicted h a] at b
    split at b
    · exact ⟨m,Option.some.inj b⟩
    contradiction
  rintro ⟨m,b⟩
  have e := lead h m
  refine ⟨m,by omega,?_⟩
  rw [predicted h a,if_pos (by omega),b]

theorem exact (a : Samples h (n+1) s) :
    signal P w s n=true ↔ ∃m,(log h m).receipt=n ∧ Wheel.high h m := by
  have e : Samples h n s := fun i l=>a _ (by omega)
  rw [signal,Bool.and_eq_true,listens h e,a n (by omega)]
  constructor
  · rintro ⟨⟨m,rfl⟩,g⟩
    exact ⟨m,rfl,g⟩
  rintro ⟨m,rfl,g⟩
  exact ⟨⟨m,rfl⟩,g⟩

theorem recurrent (cut : Nat) :
    (∃n≥cut,signal P w (trace (row h) 164) n=true) ↔ H := by
  constructor
  · rintro ⟨n,_,g⟩
    obtain ⟨m,_,v⟩ := (exact h (fun _ _=>rfl)).mp g
    exact (Wheel.single h 0).mp ⟨m,Nat.zero_le _,v⟩
  intro g
  obtain ⟨m,e,b⟩ := (Wheel.single h cut).mpr g
  have a := lead h m
  exact ⟨(log h m).receipt,by omega,(exact h (fun _ _=>rfl)).mpr ⟨m,rfl,b⟩⟩

namespace Script
open Latch.Script (P word correct)

theorem listens {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r)) (cut : Nat) :
    (∃n≥cut,signal Latch.Script.P (word p s) (trace (row (correct p s)) 164) n=true) ↔
      Halts (Two.step p) (Two.stopped p) s := recurrent (correct p s) cut

end Script
end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope
