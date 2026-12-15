import Rule30.CompassBellCrestTempoFieldCarryTrillLive

/-! The middle test of each moving triple reads actual successive heads of a growing tag tape. The tape length at that test is unbounded. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


theorem loop (w : Word) (k : Nat) :
    startTurn w+(3*k+1)=Chime.visit (seq w) (k+1) := by
  rw [startTurn,Coda.last,Chime.visit,seq,Duet.length]
  omega

theorem polarity (w : Word) : tail w=(!Chime.root (seq w)) := by
  rw [tail,show startTurn w=Chime.visit (seq w) 0+2 by
    rw [startTurn,Coda.last,Chime.visit,seq,Duet.length]]
  exact (Chime.selectors _ _).2

theorem growth (w : Word) (k : Nat) :
    let z := seq w
    let i := Chime.date z z.length+64*(k+1)
    let a := Chime.go (Duet.entry w) i
    let b := Chime.go (Duet.entry w) (i+1)
    let r := run ((Coda.code 1).row w)
    ∀u,hears r u →
      let t := 30*k+11
      flag r u t ∧ a.tape.length=64*(k+2) ∧
      a.tape.head?=some (key r u t) ∧ b.tape.head?=some (afterWait r u t 4) ∧
      afterWait r u t 4=true ∧
      (Chime.target.marked b ↔ afterWait r u t 10=true) ∧
      (afterWait r u t 10=true ↔ Chime.root z=true) := by
  dsimp only
  intro u h
  rw [(heard (inputRun w) u).mp h]
  have p := natural w (3*k+1)
  rw [loop,show stamp (3*k+1)=30*k+11 by unfold stamp slot;split <;> first | omega | split <;> omega] at p
  obtain ⟨_,a,_,b⟩ := Chime.consecutive (seq w) (Chime.visit (seq w) (k+1))
  have c := (Chime.returns (seq w) (k+1)).2
  have d := (Chime.letters (seq w) (k+1)).1
  have g := Chime.atOne (seq w) (Chime.visit (seq w) (k+1))
  rw [c] at a b g
  refine ⟨p.1,Chime.unbounded _ _,?_,?_,p.2.2.1.trans d,?_,?_⟩
  · rw [p.2.1];exact a
  · rw [p.2.2.1];exact b
  · rw [p.2.2.2];exact g
  rw [p.2.2.2,d,Bool.and_true,(Chime.returns _ _).1]

theorem negative : tail []=true := by decide +kernel

theorem switched : Oak.Last (edited [] 0 true false) false := by
  have p := retained (w:=[]) (k:=0) (by unfold Coda.last;omega) true false
  rw [negative] at p
  exact p

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
