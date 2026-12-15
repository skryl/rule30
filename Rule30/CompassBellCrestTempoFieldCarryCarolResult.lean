import Rule30.CompassBellCrestTempoFieldCarryCarolEncoding

/-! On the fixed growing source, physical local jobs emit exactly the current Siren appendant until the first flag. All earlier oscillator trials return. On a negative source this continues forever. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Rotor.Front.Pair.Compass
open Flare.Carry hiding key
open Canal.Chime (Input key pins)
open Watched.Control.Seven.Edge.Sound (Break Rings Failed alarmBit)
open Watched.Control.Seven.Edge.Sound.Port (Clear sample)

def Initial (w : Word) (j : Nat) :=
  Siren.First Clave.target (CTS.initial Clave.target.prog (Clave.input w)) (stage j)

theorem enabledMark (w : Word) :
    (∃j,controls w j=true) ↔
      Halts CTS.next Clave.target.marked (CTS.initial Clave.target.prog (Clave.input w)) := by
  constructor
  · rintro ⟨j,a⟩
    exact ⟨stage j,(Clave.marking _).mpr ((test _ _).mpr ⟨j,rfl,a⟩)⟩
  rintro ⟨i,g⟩
  obtain ⟨j,_,a⟩ := (test w i).mp ((Clave.marking _).mp g)
  exact ⟨j,a⟩

theorem exact (w : Word) :
    (alarmBit.eventually (code.row w) ↔
      ∃t,Siren.alarm (Siren.after (Clave.compiled w) t).tape=true) ∧
    (Failed (code.row w) ↔ ∀n,∃t≥4*n,∃u : Word,
      (Siren.after (Clave.compiled w) t).tape=(List.replicate (2^n) Siren.flag).flatten++u) := by
  rw [installedCode,launch,Clave.compiled,←Siren.detects,←Siren.unbounded,←enabledMark]
  exact stream _

theorem precise (w : Word) (t : Nat) :
    Break (code.row w) t ↔ ∃j,t=date j ∧ Initial w j := by
  rw [installedCode,launch]
  constructor
  · intro h
    rcases classify (controls w) with ⟨j,p,q⟩|⟨_,z⟩
    · exact ⟨j,Nat.le_antisymm (Nat.le_of_not_gt (fun l => h.first.2 _ l q.first.1))
        (Nat.le_of_not_gt (fun l => q.first.2 _ l h.first.1)),(first w j).mp p⟩
    exact False.elim (z.safe.2 h.failed)
  rintro ⟨j,rfl,p⟩
  exact ((first w j).mpr p).band.report

variable {w : Word} {j : Nat}

theorem Initial.active (h : Initial w j) : Band (code.row w) j true := by
  rw [installedCode]
  exact ((first w j).mpr h).band

theorem Initial.issued (h : Initial w j) :
    (CTS.next (atPop w j)).tape=(atPop w j).tape.tail++Siren.flag ∧
      (∀t,Siren.alarm (Siren.after (Clave.compiled w) t).tape=true ↔ 4*stage j<t) := by
  have p := (first _ _).mpr h
  exact ⟨by rw [Carol.issued p.1,p.2];rfl,Siren.exactFirst _ _ _ h⟩

theorem Initial.displays (h : Initial w j) :
    let x := code.row w
    mark x j=key ∧ run x (time j+182) (place j+212)=true ∧
      run x (time j+182) (place j+210)=true ∧
      Clear x (count j) ∧ sample x (count j)=false ∧ Break x (date j) :=
  ⟨h.active.mark,h.active.front.1,h.active.front.2,h.active.trials.1,
    h.active.trials.2,h.active.report⟩

theorem Initial.assignments (h : Initial w j) (v : Input) :
    let x := code.row w
    let y := history x j v
    (∀t,t<writeTime j → y t=run x t) ∧ pins (distance j) (y (writeTime j))=v ∧
    ((∃t,alarmBit.fires (y t)) ↔ v=key) ∧
    ((∃t,y (t+13) 0≠y t 0) ↔ v=key) :=
  ⟨unchanged _ _ _,written _ _ _,h.active.all _⟩

theorem Initial.prior (h : Initial w j) (i : Nat) (l : i<j) : Band (code.row w) i false := by
  rw [installedCode,launch]
  have p := (first _ _).mpr h
  rw [←p.1 i l]
  exact band (fun _ u => p.1 _ (by omega))

theorem negative (w : Word) (h : ¬∃j,Initial w j) :
    Rings (code.row w) ∧ ∀j,Band (code.row w) j false := by
  have p (i : Nat) : controls w i=false := by
    apply Bool.eq_false_iff.mpr
    intro q
    obtain ⟨j,a⟩ := Clave.leastHigh (s:=controls w) ⟨i,q⟩
    exact h ⟨j,(first _ _).mp a⟩
  rw [installedCode,launch]
  constructor
  · rw [allLow p];exact Watched.Control.Seven.Edge.Sound.Port.ordinaryWall.2.1
  intro j
  rw [←p j]
  exact band (fun _ _ => p _)

end Rule30.ForwardLoom.Carol
