import Rule30.DoubleRelayBobbinTrackRetryRailAlarm

/-! A one-bit intervention on the emitted value. All earlier
measurements of the observer, including every earlier retry, are
unchanged. Every reading in the selected block is inverted. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (n : Nat) (c : Channel)
local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => Queue.Diagonal.date p
local notation "K" => D (index (3*n) c)
local notation "E" => Sparse.emission p w n c
local notation "I" => Sparse.site p w n c

def edit := Queue.Flare.Copy.flip (run X E) I

def changed : Column := fun t =>
  if t<E then record p X t else run (edit p w n c) (t-E) (site p t)

theorem single (i : Int) : edit p w n c i≠run X E i ↔ i=I := by
  simp [edit,Queue.Flare.Copy.flip]

theorem front : Rightmost (edit p w n c) (run X E) I := by
  refine ⟨(single ..).mpr rfl,fun i a => ?_⟩
  exact Decidable.byContradiction (fun k => (Int.ne_of_gt a) ((single ..).mp k))

theorem phase (t : Nat) :
    I+↑t=↑E+↑t-(↑K:Int) := by
  unfold Sparse.site
  have := Queue.Diagonal.position p (index (3*n) c)
  omega

theorem prior (t : Nat) (l : t<block p K) :
    changed p w n c t=record p X t := by
  unfold changed
  split
  · rfl
  next e =>
    have d : lag p t<K := by
      have := (bounded p t).1
      have q := (Queue.Diagonal.budget p (index (3*n) c)).1
      by_cases b : K<lag p t
      · have := increasing p b;omega
      by_cases b : K=lag p t
      · rw [b] at l;omega
      omega
    have f := phase p w n c (t-E)
    have v := ((front p w n c).after (t-E)).2 (site p t) (by unfold site;omega)
    rw [←run_add,Nat.add_sub_of_le (by omega : E≤t)] at v
    exact v

theorem flips (h : w.length≤n) (t : Nat) (a : block p K≤t) (b : t<block p (K+1)) :
    changed p w n c t=(!record p X t) := by
  have e : E<t := by
    have r : 3*n+1≤index (3*n) c := by cases c <;> simp [index]
    have u : D (3*n+1)≤K := by
      rcases Nat.eq_or_lt_of_le r with m|m
      · rw [m];exact Nat.le_refl _
      exact Nat.le_of_lt (Queue.Diagonal.rising p m)
    have v := late p h c
    by_cases l : D (3*n+1)=K
    · rw [l] at v;omega
    have g := increasing p (by omega : D (3*n+1)<K)
    omega
  have f := phase p w n c (t-E)
  have u : I+↑(t-E:Nat)=site p t := by rw [site,at_block p a b];omega
  have v := ((front p w n c).after (t-E)).1
  rw [u,←run_add,Nat.add_sub_of_le (Nat.le_of_lt e)] at v
  rw [changed,if_neg (Nat.not_lt_of_ge (Nat.le_of_lt e))]
  exact Bool.eq_not_of_ne v

theorem every_copy (h : w.length≤n) {r : Nat} (a : r≤count p K) (t : Nat) :
    raw p (changed p w n c) (index (3*n) c) r t=
      (!raw p (record p X) (index (3*n) c) r t) := by
  have y := calendar p a t
  exact flips p w n c h _ y.1 y.2.1

theorem emitted_bit :
    run X E I=name (reference (Queue.panel p) (3*n)) (tape p w n).head? c ∧
    edit p w n c I=(!run X E I) :=
  ⟨Sparse.generated p w n c,Bool.eq_not_of_ne ((single ..).mpr rfl)⟩

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
