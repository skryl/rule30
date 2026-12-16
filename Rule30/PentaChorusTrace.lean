import Rule30.PentaChorusSlot

/-! The complete single-site trace of a prepared installation is
input-independent until its deadline. On a miss it stays that way. -/
namespace Rule30.Penta.Chorus
open Rotor.Front.Pair.Compass
open Queue (launch skip limit data panel)
open Queue.Flare
open HiddenTile.Ivy.Fifo (Word line table)
open TrackOrigin (board)
open DoubleRelay.Bobbin.Track
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n r : Nat) (e : Bool)

abbrev high := Column.Heartbeat.high 0

theorem rise (H : Nat) : high (deadline H)=true := by
  have g := (Column.Heartbeat.phase 0 (1+26*(H+1))).2
  rwa [show 11*(1+26*(H+1))+flightTime 0-1=deadline H by unfold deadline flightTime;omega] at g

structure Report (x : Row) (H : Nat) (P : Prop) : Prop where
  before : ∀u<deadline H,run x u 2=high u
  atTime : run x (deadline H) 2=false ↔ P
  first : P → Column.initialPair x (deadline H-1)
  forever : ¬P → ∀u,run x u 2=high u
  detects : Column.detects x ↔ P
  pulse : ∀u,Column.Heartbeat.breaks x u ↔ P ∧ deadline H=u

theorem Report.same {x y : Row} {H : Nat} {P Q : Prop}
    (f : Report x H P) (g : Report y H Q) {u : Nat} (l : u<deadline H) :
    run x u 2=run y u 2 := (f.before u l).trans (g.before u l).symm

theorem Report.of_iff {x : Row} {H : Nat} {P Q : Prop}
    (f : Report x H P) (h : P ↔ Q) : Report x H Q := by
  rwa [←h]

theorem Slot.report {H t : Nat} (h : Slot H t) (x : Row) (i : Int) :
    Report (mount H x t i) H (run x t i=true) := by
  have g := h.fits.ready (Slot.cover x i)
  have a := h.detects x i
  have d := h.pulse x i
  cases b : run x t i
  · have z := Column.Heartbeat.forever g
      (mt (Column.equivalence g).mpr (mt a.mp (by simp [b])))
    rw [b] at a
    rw [b] at d
    exact ⟨fun u _ => z u,by rw [(z _).trans (rise H)];simp,by simp,fun _ => z,a,d⟩
  have f := h.sent x i b
  have y := Column.Heartbeat.clock g f
  have q : Column.initialPair (mount H x t i) (deadline H-1) := by
    rw [Column.time g,show deadline H-1+2=deadline H+1 by unfold deadline;omega]
    exact f
  rw [b] at a
  rw [b] at d
  exact ⟨y.2.1,iff_of_true y.2.2.2 rfl,fun _ => q,by simp,a,d⟩

end Rule30.Penta.Chorus
