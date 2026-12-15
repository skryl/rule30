import Rule30.CompassBellCrestTempoFieldCarryAltoRead

/-! Every Chime pair has an actual contact. In the stationary regime the middle pair in each triple comes from a growing tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


open Trill (seq startTurn)

def system (w : Word) := run (code.row w)
def date (w : Word) (j : Nat) := stamp (Coda.last w 1) j

theorem paired (w : Word) (j : Nat) :
    Read (system w) (date w j) (Chime.current (seq w) (startTurn w+j))
      (Chime.menu (seq w) (startTurn w+j)) := by
  have l : j%3<3 := by omega
  rw [show startTurn w+j=startTurn w+3*(j/3)+j%3 by omega,
    Trill.menu _ _ l,Trill.values _ _ l,Trill.polarity]
  exact (regular w).read j

theorem heads (w : Word) (j : Nat) :
    let x := system w
    let t := date w j
    let k := startTurn w+j
    let i := Chime.date (seq w) k
    let u := Chime.go (Duet.entry w) i
    let v := Chime.go (Duet.entry w) (i+1)
    shot x t ∧ u.tape.head?=some (ask x t) ∧ v.tape.head?=some (follow x t (-8730)) ∧
      v.phase.val=u.phase.val+1 ∧ (Chime.target.marked v ↔ follow x t (-8722)=true) := by
  obtain ⟨a,b,c,d⟩ := Chime.consecutive (seq w) (startTurn w+j)
  obtain ⟨g,r,p,q⟩ := paired w j
  dsimp only
  rw [r,p,q]
  exact ⟨g,b,d,by rw [Duet.entry];exact c.trans (congrArg (·+1) a.symm),Chime.atOne _ _⟩

theorem allPairs (w : Word) (k : Nat) :
    let a := Chime.current (seq w) k
    let b := Chime.menu (seq w) k
    if k<startTurn w then
      Contacts (run (code.row w) (period*k+8614)) (-8614) a b ∧
        (Coda.visit w k ↔ Choral.raw (code.row w) k=true)
    else
      Read (system w) (date w (k-startTurn w)) a b ∧
        (Coda.visit w k ↔ follow (system w) (date w (k-startTurn w)) (-8722)=true) := by
  dsimp only
  split
  · have g : k≤Coda.last w 1 := by unfold startTurn at *;omega
    exact ⟨live w k g,(marked w k g).symm⟩
  have q := paired w (k-startTurn w)
  have h := heads w (k-startTurn w)
  dsimp only at h
  rw [Nat.add_sub_of_le (show startTurn w≤k by omega)] at q h
  exact ⟨q,h.2.2.2.2⟩

theorem growth (w : Word) (k : Nat) :
    let z := seq w
    let i := Chime.date z z.length+64*(k+1)
    let a := Chime.go (Duet.entry w) i
    let b := Chime.go (Duet.entry w) (i+1)
    let r := system w
    let t := date w (3*k+1)
    shot r t ∧ a.tape.length=64*(k+2) ∧
      a.tape.head?=some (ask r t) ∧ b.tape.head?=some (follow r t (-8730)) ∧
      follow r t (-8730)=true ∧
      (Chime.target.marked b ↔ follow r t (-8722)=true) ∧
      (follow r t (-8722)=true ↔ Chime.root z=true) := by
  dsimp only
  have p := paired w (3*k+1)
  rw [Trill.loop] at p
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


end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
