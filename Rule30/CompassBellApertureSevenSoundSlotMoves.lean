import Rule30.CompassBellApertureSevenSoundSlotLayout

/-! Unique physical moves and a raw report exactly at the
generated head. On a missing run the actual Queue keeps writing
indefinitely with every report false. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open Rotor.Front.Pair.Compass.Queue
open Flare
open Focus.Path (elapsed)
open SparseTag (Bits Mark)

def start (v : Bits) (i : Nat) := Envelope.stamp (period (level v)) Extended.prog v i

namespace Data
variable (a : Data) (p : Nat) (l : p≤a.m) (b : Bool) {i : Nat}
include l

theorem moves (h : (a.pair p l).Live b i) :
    let v := a.raw p b
    let c := clock v
    let s := (a.pair p l).stateAt b i
    let z := elapsed Extended.prog v i
    c.State s z ∧ c.parse (c.row z) (3*i) s.tape=true ∧
    ∃u,0<u ∧ (∀d,c.RawMove (Fast.shape Extended.prog) (c.row z) d ↔ d=u) ∧
      z+u=elapsed Extended.prog v (i+1) ∧ c.State (CTS.next s) (z+u) :=
  Focus.Path.move (loaded _) (w:=a.raw p b) (seed _).1 ((a.pair p l).active b h)

theorem reports (h : (a.pair p l).Live b i) :
    (clock (a.raw p b)).RawReport (Fast.shape Extended.prog) 3 i 0 ↔
      Mark ((a.pair p l).tape b i) := by
  let q := a.pair p l
  let c := clock (a.raw p b)
  have g := (c.rawMarkedStep (p:=Envelope.target SparseTag.target) (loaded _)
    (c.start (p:=Extended.prog) (w:=a.raw p b) (seed _).1) i).symm
  change c.RawReport _ _ _ _ ↔ (Envelope.target SparseTag.target).marked (q.stateAt b i) at g
  rw [q.copyAt b h] at g
  exact g

theorem firstReport :
    let v := a.raw p true
    let c := clock v
    let k := index a.n
    let z := age v
    (∀i<k,¬c.RawReport (Fast.shape Extended.prog) 3 i 0) ∧
    c.RawReport (Fast.shape Extended.prog) 3 k 0 ∧
    c.State (SparseTag.atPhase 3 (SparseTag.Ratio.payload a.n)) z ∧
    c.parse (c.row z) (3*k) (SparseTag.Ratio.payload a.n)=true ∧ c.Mark 14 3 (c.row z) := by
  let q := a.pair p l
  have h : q.Live true q.index := fun _ => Nat.le_refl _
  have r := (a.reports p l true h).mpr q.marked
  have v := a.moves p l true h
  have s := q.copyAt true h
  change q.stateAt true q.index=Envelope.copy SparseTag.target
    (Focus.Path.state SparseTag.program (a.raw p true) (index a.n)) at s
  rw [a.generated p l] at s
  have z : elapsed Extended.prog (a.raw p true) q.index=age (a.raw p true) :=
    q.markedAge.trans (a.pairAge p l true).symm
  dsimp only at v
  change q.stateAt true q.index=_ at s
  have e : (a.pair p l).stateAt true q.index=_ := s
  rw [e,z] at v
  have y := (Focus.Path.reaches (p:=Extended.prog) (w:=a.raw p true) (k:=q.index)
    (fun j t => q.active true h j (by omega))).1
  change (q.stateAt true q.index).phase=_ at y
  rw [s] at y
  exact ⟨fun j g f => (q.before j g).2 ((a.reports p l true
    (i:=j) (fun _ => Nat.le_of_lt g)).mp f),r,v.1,v.2.1,
    3*q.index,_,congrArg Fin.val y.symm,v.2.1⟩

theorem rises (h : (a.pair p l).Live b i) :
    start (a.raw p b) i<start (a.raw p b) (i+1) := by
  obtain ⟨_,_,u,g,_,e,_⟩ := a.moves p l b h
  rw [start,start,Envelope.stamp,Envelope.stamp,←e]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (positive _)

theorem atEnd : start (a.raw p true) (index a.n)=time (a.raw p true) := by
  have z : elapsed Extended.prog (a.raw p true) (index a.n)=(a.pair p l).age :=
    (a.pair p l).markedAge
  rw [start,Envelope.stamp,time,a.pairAge p l true,z]

theorem earlyTime (h : (a.pair p l).Live true i) :
    start (a.raw p true) i≤time (a.raw p true) := by
  rw [←a.atEnd p l]
  have u : i≤index a.n := h rfl
  rcases Nat.lt_or_eq_of_le u with z|rfl
  · exact Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left
      (Focus.Path.earlier (loaded _) (w:=a.raw p true) (seed _).1
        (fun j g => (a.pair p l).active true (i:=index a.n)
          (fun _ => Nat.le_refl _) j (by omega)) z) (positive _))
  exact Nat.le_refl _

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
