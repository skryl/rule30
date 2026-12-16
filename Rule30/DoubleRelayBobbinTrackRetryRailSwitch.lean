import Rule30.DoubleRelayBobbinTrackRetryRailEdit

/-! Switching the signal at an actual post-input command changes
the corresponding head or empty decision, for any retry choices
recorded in the clock plan. The register before that step agrees. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable {p : CTS.Program} {r : Choices} (w : Word) {n : Nat}
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X
local notation "D" => Queue.Diagonal.date p
local notation "T" => elapsed p w n

theorem same_cursor (a : Valid p r) (c : Channel) :
    reg p r (changed p w n c) n=reg p r F n := by
  cases n with
  | zero => rfl
  | succ n =>
    refine (causal a (fun t h => prior p w _ c t ?_)).1
    have u := disjoint p n
    have v : 3*(n+1)+1≤index (3*(n+1)) c := by cases c <;> simp [index]
    rcases Nat.eq_or_lt_of_le v with l|l
    · rw [l] at u;omega
    have k := increasing p (Queue.Diagonal.rising p l)
    omega

theorem decision (a : Valid p r) (h : w.length<n) (c : Channel) :
    answer p r (changed p w n c) n=sense p (changed p w n c) (3*n) T (r n true) := by
  rw [answer,same_cursor w a,after_input w a h]
  rfl

theorem inverted (a : Valid p r) (h : w.length≤n) (c : Channel) :
    trial p (changed p w n c) (3*n) T (r n true) c=
    (!trial p F (3*n) T (r n true) c) :=
  every_copy p w n c h (Valid.fits p r a n true c) _

theorem untouched (a : Valid p r) :
    trial p (changed p w n .late) (3*n) T (r n true) .head=
      trial p F (3*n) T (r n true) .head := by
  apply prior
  have x := (calendar p (Valid.fits p r a n true .head)
    (T+(Queue.panel p).P*due (3*n) .head)).2.1
  have l : D (3*n+1)<D (3*n+2) := Queue.Diagonal.rising p (by omega)
  simp only [index] at x ⊢
  by_cases e : D (3*n+1)+1=D (3*n+2)
  · rwa [e] at x
  exact Nat.lt_trans x (increasing p (by omega))

theorem high_switch (a : Valid p r) (h : w.length<n) :
    answer p r (changed p w n .head) n=some true ↔ (tape p w n).head?≠some true := by
  rw [decision w a h,sense,inverted w a (Nat.le_of_lt h),physical p w
    (Valid.fits p r a n true) (arrival p w n)]
  cases (tape p w n).head? with
  | none => simp [name]
  | some b => cases b <;> simp [name]

theorem low_switch (a : Valid p r) (h : w.length<n) :
    answer p r (changed p w n .late) n=Sparse.swap (tape p w n).head? := by
  rw [decision w a h,sense,inverted w a (Nat.le_of_lt h),untouched w a,
    physical p w (Valid.fits p r a n true) (arrival p w n),
    physical p w (Valid.fits p r a n true) (arrival p w n)]
  cases (tape p w n).head? with
  | none => rfl
  | some b => cases b <;> rfl

theorem extinguish (a : Valid p r) (h : w.length<n) (e : tape p w n=[]) :
    let t := Sparse.emission p w n .late
    let i := Sparse.site p w n .late
    run X t i=true ∧ edit p w n .late i=false ∧
      answer p r F n=none ∧ answer p r (changed p w n .late) n=some false := by
  obtain ⟨u,v⟩ := emitted_bit p w n .late
  rw [low_switch w a h,online w a,e]
  rw [e] at u
  rw [u] at v
  exact ⟨u,v,rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
