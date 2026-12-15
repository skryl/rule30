import Rule30.CompassBellCrestTempoFieldCarryAltoPacket

/-! A single temporal detector at site −8720 reports every marked second head, in order, forever. It needs no tape, launch clock or transfer date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


open Trill (seq startTurn)

def finish (w : Word) (k : Nat) :=
  if k<startTurn w then pulse k+91 else date w (k-startTurn w)+1

theorem late (w : Word) (j : Nat) :
    Coda.visit w (startTurn w+j) ↔ Chime.root (seq w)=true ∧ ∃i,j=3*i+1 := by
  change Chime.target.marked
    (Chime.go (Chime.start (seq w)) (Chime.date (seq w) (startTurn w+j)+1)) ↔ _
  have e : startTurn w=(seq w).length+2 := by rw [startTurn,Coda.last,seq,Duet.length]
  rw [←Chime.sample,Chime.rawTests _ _ (by omega)]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,g⟩
    exact ⟨i-1,by unfold Chime.visit at g;omega⟩
  rintro ⟨i,rfl⟩
  exact ⟨i+1,by unfold Chime.visit;omega⟩

theorem edge (w : Word) : ¬Coda.visit w (Coda.last w 1) := by
  rw [Coda.visit,Duet.entry,Chime.atOne,Duet.menu]
  change ¬(_&&Coda.controls w (Coda.last w 1))=true
  rw [(root w).2,Bool.and_false];decide

theorem exact (w : Word) (t : Nat) :
    report (system w) t ↔ ∃k,t=finish w k ∧ Coda.visit w k := by
  rw [report,hits,system,(regular w).high]
  constructor
  · rintro (⟨l,k,c,p,q⟩|⟨a,j,p⟩)
    · exact ⟨k,by rw [finish,if_pos (by unfold startTurn;omega)];omega,q⟩
    refine ⟨startTurn w+(3*j+1),?_,(late w _).mpr ⟨a,j,rfl⟩⟩
    rw [finish,if_neg (by omega),Nat.add_sub_cancel_left]
    exact p
  rintro ⟨k,rfl,h⟩
  rw [finish]
  split
  · rename_i g
    have c : k<Coda.last w 1 := by
      by_cases e : k=Coda.last w 1
      · exact False.elim (edge w (e ▸ h))
      unfold startTurn at g;omega
    exact Or.inl ⟨by omega,k,c,by omega,h⟩
  rename_i g
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  obtain ⟨a,i,rfl⟩ := (late _ _).mp h
  rw [Nat.add_sub_cancel_left]
  exact Or.inr ⟨a,i,rfl⟩

theorem orderedReports (w : Word) {i j : Nat} (l : i<j) : finish w i<finish w j := by
  unfold finish
  split
  · split
    · unfold pulse period;omega
    unfold pulse date stamp origin Recur.anchor window period
    unfold startTurn at *
    omega
  split
  · omega
  unfold date
  exact Nat.succ_lt_succ (strict (by omega))

theorem converted (w : Word) :
    Halts CTS.next Chime.target.marked (Duet.entry w) ↔ occurs (code.row w) := by
  change _ ↔ ∃t,report (system w) t
  simp only [exact]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨k,rfl⟩ := Chime.active (seq w) i h
    exact ⟨_,k,rfl,h⟩
  rintro ⟨_,k,_,h⟩
  exact ⟨_,h⟩

theorem correct (w : Word) :
    SparseTag.Reaches (CTS.initial SparseTag.program w) ↔ occurs (code.row w) :=
  (Duet.source w).trans (converted w)

theorem nonregular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular (fun w => occurs (code.row w)) :=
  SparseTag.nonregular (fun _ _ => (correct _).symm)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
