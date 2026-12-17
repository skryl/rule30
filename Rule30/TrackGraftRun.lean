import Rule30.TrackGraftContacts

/-! Exact generation snapshots for both geometries. Ordinary
cyclic-tag command counts are recovered from the source theorem.
The raw alarm reads no phase, command count or generation count. -/
namespace Rule30.TrackGraft
open DoubleRelay.Bobbin
open TrackBrake (phase clock stop)
set_option Elab.async false

variable {d : Nat}

theorem generations (v : List (Group d)) (j : Nat) (l : j≤2*d+2) :
    snapshot (load d (data v)) d (clock j) (data v).length (phase j)=
      (Code.epoch (input (data v)) j).tape := by
  have h : 2*(j/2)+(phase j).toNat=j := by
    unfold phase
    by_cases e : j%2=1
    · rw [decide_eq_true e,Bool.toNat_true];omega
    rw [decide_eq_false e,Bool.toNat_false];omega
  have q := snapshot_frame (k:=j/2) (y:=phase j) v (by rw [tickAt,h];unfold stop clock;omega)
  rw [tickAt,h,←epoch v (j/2) (phase j) (by omega),h] at q
  exact q

theorem Group.snapshot_at (g : Group d) (j : Nat) (l : j≤2*d+4) :
    snapshot g.plane (d+1) (clock j) g.pairs.length (phase j)=
      (Code.epoch (input g.pairs) j).tape := by
  rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with e|e
  · have a := g.left (Nat.le_refl _) (k:=j/2) (y:=false) (by
      unfold tickAt endTime stop clock;rw [Bool.toNat_false];omega)
    rw [tickAt,Bool.toNat_false,←e,Nat.add_zero j] at a
    have b := g.even_source (k:=j/2) (by omega)
    rw [←e] at b
    rw [show phase j=false by unfold phase;rw [decide_eq_false (by omega)],a,b]
  have a := g.left (Nat.le_refl _) (k:=j/2) (y:=true) (by
    unfold tickAt endTime stop clock;rw [Bool.toNat_true];omega)
  rw [tickAt,Bool.toNat_true,←e] at a
  have b := g.odd_source (k:=j/2) (by omega)
  rw [←e] at b
  rw [show phase j=true by unfold phase;rw [decide_eq_true (by omega)],a,b]

theorem Group.literal_command (g : Group d) (j : Nat) (l : j≤2*d+4) :
    let c := input g.pairs
    snapshot g.plane (d+1) (clock j) g.pairs.length (phase j)=
      (iterateSource CTS.next c (Code.elapsed c j)).tape := by
  dsimp only
  rw [Code.source,g.snapshot_at j l]

theorem Group.times (g : Group d) (t : Nat) :
    alarm.fires (run (install.row (unpack g.pairs)) t) ↔ t=endTime d ∧
      Halts CTS.next CTS.halted (input g.pairs) := by
  rw [g.portal.criterion,g.halts,Bool.not_eq_true']

theorem Group.empty (g : Group d) :
    snapshot g.plane (d+1) (endTime d) g.pairs.length false=[] ↔ g.bit=false := by
  have a := g.snapshot_at (2*(d+2)) (by omega)
  rw [show phase (2*(d+2))=false by simp [phase],input,table,Weave.at_round,
    Weave.Machine.simulated,g.final,show clock (2*(d+2))=endTime d by unfold endTime stop clock;omega] at a
  rw [a]
  split
  · rename_i b
    have l := Nat.two_pow_pos d
    obtain ⟨m,e⟩ : ∃m,2^d=m+1 := ⟨2^d-1,by omega⟩
    rw [e,copies,List.replicate_succ,List.flatten_cons,payload,List.cons_append,b]
    exact iff_of_false (by intro f;contradiction) (by decide)
  rename_i b
  exact iff_of_true rfl (Bool.eq_false_iff.mpr b)

theorem Group.stationary (g : Group d) (t : Nat) :
    alarm.fires (run (install.row (unpack g.pairs)) t) ↔ t=endTime d ∧
      snapshot g.plane (d+1) (endTime d) g.pairs.length false=[] := by
  rw [g.empty,g.times,g.halts]

end Rule30.TrackGraft
