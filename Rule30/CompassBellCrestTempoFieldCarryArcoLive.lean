import Rule30.CompassBellCrestTempoFieldCarryArcoSource

/-! A permanent change at an arbitrarily late pair. Either of two independent taps suppresses every later moving mark. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
open Pulse (Word)
open Recur
open Choral
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)
open Trill (Shape head moveAt)


open Trill (seq tail startTurn hears)

variable {x : Row} {r : Nat → Row} {n u : Nat} {s e f : Bool} {w : Word}

theorem live (h : hears (run ((Coda.code 1).row w)) u) (j : Nat) :
    let z := run (origin (run ((Coda.code 1).row w)) u)
    let i := Chime.date (seq w) (startTurn w+j)
    let a := Chime.go (Duet.entry w) i
    let b := Chime.go (Duet.entry w) (i+1)
    let t := stamp j
    seen z t ∧ a.tape.head?=some (key z t) ∧
      b.tape.head?=some (point z (t+waitFor z t) 0) ∧
      b.phase.val=a.phase.val+1 ∧ (Chime.target.marked b ↔ answer z t=true) := by
  obtain ⟨a,b,c,d⟩ := Chime.consecutive (seq w) (startTurn w+j)
  obtain ⟨p,v,y,m⟩ := pairsAt (installed h) j
  dsimp only [key,waitFor,answer]
  rw [v,y,m]
  exact ⟨p,b,d,c.trans (congrArg (·+1) a.symm),Chime.atOne _ _⟩

theorem growth (h : hears (run ((Coda.code 1).row w)) u) (k : Nat) :
    let z := run (origin (run ((Coda.code 1).row w)) u)
    let i := Chime.date (seq w) (seq w).length+64*(k+1)
    let y := Chime.go (Duet.entry w) i
    let t := 30*(k+1)
    y.tape.length=64*(k+2) ∧ y.tape.head?=some (key z t) ∧
      (Chime.target.marked (Chime.go (Duet.entry w) (i+1)) ↔ answer z t=true) := by
  have p := live h (3*k+1)
  dsimp only at p
  rw [Trill.loop,(Chime.returns _ _).2,
    show stamp (3*k+1)=30*(k+1) by unfold stamp slot;split <;> omega] at p
  exact ⟨Chime.unbounded _ _,p.2.1,p.2.2.2.2⟩

theorem arrive (h : Stable x s) (k : Nat) :
    Stable (point (run x) (30*k)) s := by
  rw [show 30*k=30*k+0 by rfl,viewAt (ready h) k (by decide),camera,Nat.add_zero,
    show 30*k=10*(3*k) by omega,show (3:Int)*↑k=↑(3*k:Nat) by omega]
  exact later h _

theorem inhibit (h : hears (run ((Coda.code 1).row w)) u)
    (p : Chime.root (seq w)=true) (k : Nat) (g : e≠f) :
    let r := run (origin (run ((Coda.code 1).row w)) u)
    let t := 30*(k+1)
    let x := point r t
    let z := trace x e f
    Read r t true true ∧ Read z 0 true true ∧
    (∀t,seen z t ↔ seen (run x) t) ∧
    ∀m j,j<3 → 0<m ∨ 0<j →
      let d := 30*m+slot j
      Read z d (first true j) (second j) ∧
      key z d=(!key (run x) d) ∧ waitFor z d≠waitFor (run x) d ∧
      answer z d=false ∧ answer (run x) d=second j := by
  have q := installed h
  rw [Trill.polarity,p] at q
  have a := arrive q (k+1)
  obtain ⟨u,v,b⟩ := response a g
  refine ⟨natural q (k+1) (j:=0) (by decide),u,v,?_⟩
  intro m j l y
  exact ⟨b m j l y,changes a g l y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
