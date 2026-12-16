import Rule30.DoubleRelayBobbinTrackSoloGate

/-! Static one-sample dates and a one-register transducer. Even on arbitrarily corrupted records, the next sample needs no independent command index. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

open Retry.Sparse
open Locator.Probe (field)

def drive (p : CTS.Program) (g : Nat) (f : End.Code) (C : Column) : Nat → Nat
  | 0 => 0
  | n+1 => gate p g f (drive p g f C n) (C (date p g n))

def answer (p : CTS.Program) (g : Nat) (f : End.Code) (C : Column) (n : Nat) :=
  (turn p g f (drive p g f C n) (C (date p g n))).1

variable {p : CTS.Program} {g i n : Nat} {C D : Column} {f : End.Code} {w : Word}

theorem later (p : CTS.Program) (g : Nat) (h : i<n) : date p g i < date p g n :=
  Nat.add_lt_add_left (Queue.Diagonal.rising p (by omega)) _

theorem bound (p : CTS.Program) (g n : Nat) :
    n<date p g n ∧ date p g n < g+2*((Queue.panel p).P*2^(3*n+1)) := by
  have t := Queue.Diagonal.budget p (3*n+1)
  unfold date tick
  omega

theorem indexed (h : drive p g f C n≠2) : Single.address (drive p g f C n)=n := by
  induction n with
  | zero => rw [drive,Single.address,if_neg (by decide)]
  | succ n ih =>
    rw [drive] at h ⊢
    have k : drive p g f C n≠2 := by intro d; rw [d,dark] at h; contradiction
    dsimp only [gate] at h ⊢
    split at h
    · contradiction
    next l =>
      rw [if_neg l]
      exact (Decidable.byContradiction (fun r => l (Or.inr (Or.inl r)))).trans (congrArg (·+1) (ih k))

/-- For *every* column, the date-driven definition is observationally
the iteration of a single integer. A dark state needs no more bits. -/
theorem schedule (p : CTS.Program) (g : Nat) (f : End.Code) (C : Column) (n : Nat) :
    drive p g f C (n+1)=
      let z := drive p g f C n
      if z=2 then 2 else gate p g f z (C (query p g z)) := by
  rw [drive]
  dsimp only
  by_cases h : drive p g f C n=2
  · rw [h,dark,if_pos rfl]
  rw [if_neg h,query,indexed h]

theorem sparse (f : End.Code) (h : ∀i<n,C (date p g i)=D (date p g i)) :
    drive p g f C n=drive p g f D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [drive,drive,ih (fun i l => h i (by omega)),h n (by omega)]

theorem stays (h : drive p g f C i=2) (l : i≤n) : drive p g f C n=2 := by
  induction l with
  | refl => exact h
  | step _ ih => rw [drive,ih,dark]

local notation "X" => column (field p g w)
variable (a : f.accept w) (live : ∀n,Retry.tape p w n≠[])
include a live

theorem valid (g n : Nat) : Valid p w n (drive p g f (column (field p g w)) n) := by
  induction n with
  | zero => exact initial p w
  | succ n h => exact (clean a h (live n) g).2

theorem answers (g n : Nat) :
    some (answer p g f (column (field p g w)) n)=(Retry.tape p w n).head? :=
  (clean a (valid a live g n) (live n) g).1

theorem broken (l : w.length≤i) (u : ∀j<i,D (date p g j)=(X) (date p g j))
    (v : D (date p g i)≠(X) (date p g i)) :
    drive p g f D (i+1)=2 := by
  rw [drive,sparse f u,Bool.eq_not_of_ne v]
  exact reject a (valid a live g i) (live i) l g

end Rule30.DoubleRelay.Bobbin.Track.Solo
