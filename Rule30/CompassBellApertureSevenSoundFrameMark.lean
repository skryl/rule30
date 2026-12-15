import Rule30.CompassBellApertureSevenSoundFrameCode

/-! Raw Queue histories and first generated contact for the
actual strobe of period 6929 times the reference period. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open Flare SparseTag Tower.Sentry
open Tower.Sentry renaming flip → flipCell

variable (xs : Bits) (n : Nat)

theorem reports (b : Bool) {i : Nat} (h : (Extended.pair xs n).Live b i) :
    let q := Extended.pair xs n
    (clock xs n b).RawReport (Fast.shape Extended.prog) 3 i 0 ↔
      Mark (q.tape b i) := by
  let q := Extended.pair xs n
  let c := clock xs n b
  have g := (c.rawMarkedStep (p:=Envelope.target SparseTag.target) (loaded xs n b)
    (c.start (p:=Extended.prog) (w:=Tide.raw xs n b) rfl) i).symm
  change c.RawReport _ _ _ _ ↔ (Envelope.target SparseTag.target).marked (q.stateAt b i) at g
  rw [q.copyAt b h] at g
  exact g

theorem moves (b : Bool) {i : Nat} (h : (Extended.pair xs n).Live b i) :
    let c := clock xs n b
    let q := Extended.pair xs n
    let s := q.stateAt b i
    let a := Flare.Focus.Path.elapsed Extended.prog (Tide.raw xs n b) i
    c.State s a ∧ c.parse (c.row a) (3*i) s.tape=true ∧
    ∃u,0<u ∧ (∀d,c.RawMove (Fast.shape Extended.prog) (c.row a) d ↔ d=u) ∧
      a+u=Flare.Focus.Path.elapsed Extended.prog (Tide.raw xs n b) (i+1) ∧
      c.State (CTS.next s) (a+u) :=
  Flare.Focus.Path.move (loaded xs n b) (w:=Tide.raw xs n b) rfl ((Extended.pair xs n).active b h)

theorem occupied :
    let c := clock xs n true
    let i := Tide.index xs.length n
    let a := Tide.age xs n
    c.RawReport (Fast.shape Extended.prog) 3 i 0 ∧
    (∀k<i,¬c.RawReport (Fast.shape Extended.prog) 3 k 0) ∧
    Canal.Age.Run Extended.prog c 0 i a ∧ c.Mark 14 3 (c.row a) := by
  let q := Extended.pair xs n
  let c := clock xs n true
  have r := (reports xs n true (i:=q.index) (fun _ => Nat.le_refl _)).mpr q.marked
  refine ⟨r,fun j h e => (q.before j h).2 ((reports xs n true (i:=j)
    (fun _ => Nat.le_of_lt h)).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Canal.Age.raw (loaded xs n true) r
  have a := g.edge (w:=q.raw true) rfl
  change Rotor.Front.Pair.Compass.Queue.launch 0 (q.raw true)+u=
    Rotor.Front.Pair.Compass.Queue.launch (3*q.index) (q.stateAt true q.index).tape at a
  rw [q.copyAt true (fun _ => Nat.le_refl _)] at a
  have h : u=q.age := Nat.add_left_cancel (a.trans q.arrival.symm)
  rw [Extended.age] at h
  rw [←h]
  exact ⟨g,z⟩

private theorem markedStamp :
    let c := clock xs n true
    ∃w,c.E+Tide.age xs n=Rotor.Front.Pair.Compass.Queue.launch (Tide.address xs.length n) (true::w) := by
  have e : (clock xs n true).E=Tide.entry xs n true := literal _ _ _
  dsimp only
  rw [e,Tide.arrival,Tide.rank,Ratio.payload]
  exact ⟨_,rfl⟩


def edited (b : Bool) := Canal.Fork.cut (clock xs n b) (Later.count xs.length n) (opening xs n)

theorem erased :
    let c := clock xs n true
    ¬c.Mark 14 3 (Canal.Fork.viewed c (Later.count xs.length n) (opening xs n) 0) := by
  obtain ⟨_,h⟩ := markedStamp xs n
  exact Canal.Fork.noMark h
    (Canal.Fork.contrast (t:=opening xs n) (d:=0) (m:=Tide.age xs n) rfl) _ _

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
