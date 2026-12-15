import Rule30.CompassBellApertureSevenSoundSlotMoves

/-! The ordinary two-site readout decides the moving source on
every promised word. Each first positive alarm arrives inside
the same raw marked command on that orbit. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer.Data
open Rotor.Front.Pair.Compass.Queue
open Flare
open SparseTag (Mark)

variable (a : Data) (p : Nat) (l : p≤a.m)

theorem short : 2*entry a.filled<rank a.n := by
  have h : entry a.filled≤2^(3*a.size) := by
    have g := (Rotor.Front.Pair.Compass.Queue.range 0 a.filled).2
    rw [Rotor.Front.Pair.Compass.Queue.limit,a.filledLength,Nat.zero_add] at g
    exact g
  have z : 3*a.size+2≤3*index a.n := by
    unfold size m index SparseTag.Tide.index SparseTag.Ratio.index SparseTag.Ratio.size;omega
  have k := Nat.pow_le_pow_right (by decide : 0<2) z
  have u : 0<rank a.n := (Rotor.Front.Pair.Compass.Queue.range _ _).1
  have y := (Nat.le_of_dvd u (rankDiv _))
  have := Nat.two_pow_pos (3*a.size)
  rw [Nat.pow_succ,Nat.pow_succ] at k
  omega

include l

theorem stageBound (b : Bool) : 533*stages (a.raw p b)<time (a.raw p b) := by
  have u := a.fits p l b
  have g := a.stamp p l b
  have y := a.short
  have z := Nat.mul_lt_mul_of_pos_left
    (show rank a.n<age (a.raw p b)+age (a.raw p b) by omega) (positive a.n)
  rw [Nat.mul_add] at z
  unfold epoch at u
  unfold time at *
  rw [a.readLevel p b l] at u ⊢
  omega

theorem inside (j : Nat) (h : 4*j≤time (a.raw p true)) :
    let v := a.raw p true
    time v<first v+1677*j ∧ first v+1677*j+98<start v (index a.n+1) := by
  let v := a.raw p true
  let q := a.pair p l
  have z : q.Live true q.index := fun _ => Nat.le_refl _
  have e : (Envelope.target SparseTag.target).marked
      (Focus.Path.state Extended.prog v (index a.n)) := by
    change (Envelope.target SparseTag.target).marked (q.stateAt true q.index)
    rw [q.copyAt true z];exact q.marked
  have t : start v (index a.n)=time v := a.atEnd p l
  have g := Envelope.inside (w:=v) (i:=index a.n) (positive (level v))
    (fun k r => q.active true z k (Nat.lt_succ_of_lt r)) e.2 (Envelope.cushion e)
    (j:=time v) (Nat.le_of_eq t.symm)
  change start v (index a.n)<Shell.date (start v (index a.n)) (time v) ∧
    Shell.date (start v (index a.n)) (time v)<start v (index a.n+1) at g
  rw [t] at g
  have r : 533*stages v<time v := a.stageBound p l true
  change 4*j≤time v at h
  change time v<first v+1677*j ∧ first v+1677*j+98<start v (index a.n+1)
  unfold first Shell.date offset at *
  omega

theorem receiver (j : Nat) :
    let v := a.raw p true
    let x := view (physical v) j
    let F := first v+1677*j
    Break x F ∧ Two.Both x (F+98) := by
  let v := a.raw p true
  dsimp only
  rw [show first (a.raw p true)+1677*j=Shell.date (time v) (offset v+j) by
    unfold v first Shell.date;omega]
  have g := Shell.across (a.entered p l true) j
  exact ⟨Shell.broken g,Two.direct g⟩

variable (b : Bool) {i : Nat}

theorem during (h : (a.pair p l).Live b i) :
    let v := a.raw p b
    Mark ((a.pair p l).tape b i) ↔ ∃t,start v i≤t ∧ t<start v (i+1) ∧
      Two.alarm.fires (run (physical v) t) := by
  let q := a.pair p l
  constructor
  · intro g
    obtain ⟨rfl,e⟩ := q.last h g
    have s : i=index a.n := e
    rw [s,a.atEnd p l]
    have z := a.inside p l 0 (Nat.zero_le _)
    dsimp only at z
    rw [Nat.mul_zero,Nat.add_zero] at z
    exact ⟨first (a.raw p true)+98,Nat.le_trans (Nat.le_of_lt z.1) (Nat.le_add_right _ _),
      z.2,(Two.direct (a.entered p l true)).now⟩
  rintro ⟨t,_,u,g⟩
  have e := (Two.output (a.entered p l b)).1.mp ⟨t,g⟩
  subst b
  apply Classical.byContradiction
  intro f
  have y := Nat.lt_of_lt_of_le u (a.earlyTime p l (q.nextLive h f))
  exact (Two.direct (a.entered p l true)).earlier t (by unfold Shell.date;omega) g

theorem command (h : (a.pair p l).Live b i) :
    let v := a.raw p b
    (clock v).RawReport (Fast.shape Extended.prog) 3 i 0 ↔
      ∃t,start v i≤t ∧ t<start v (i+1) ∧ Two.alarm.fires (run (physical v) t) :=
  (a.reports p l b h).trans (a.during p l b h)

end Rule30.Watched.Control.Seven.Edge.Sound.Transfer.Data
