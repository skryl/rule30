import Rule30.CompassBellCrestTempoFieldCarryTrillTail

/-! Fixed exteriors and a single Rule 30 orbit supply all pairs, including every productive return. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


def exit (w : Word) :=
  view (run ((Coda.code 1).row w) (Recur.anchor (Coda.last w 1))) (-8697)

def ask (x : Row) (t : Nat) := point x t 0
def waitFor (x : Row) (t : Nat) := delay (ask x t)
def query (x : Row) (t : Nat) (i : Nat) :=
  point x (t+waitFor x t) (-↑(i-waitFor x t : Nat))

variable {w : Word} {x : Row} {a b : Bool} {t : Nat}

theorem Read.live (h : Read x t a b) :
    seen x t ∧ ask x t=a ∧ query x t 4=b ∧ query x t 10=(a&&b) := by
  obtain ⟨g,c,d,e⟩ := h
  unfold query waitFor ask
  rw [c]
  exact ⟨g,rfl,d,e⟩

theorem starts (w : Word) : Oak.Last (exit w) (tail w) := by
  rw [exit,Coda.launch,tail,Chime.current,seq,Duet.menu]
  exact Coda.endPoint _ _

theorem location (w : Word) (t : Nat) (i : Int) :
    point (exit w) t i =
      run ((Coda.code 1).row w) (Recur.anchor (Coda.last w 1)+(43+t))
        (-8697+((follow (exit w) t).site+i)) := by
  rw [point,view,exit,Fir.view_run,view,←run_add]

theorem paired (w : Word) (j : Nat) :
    Read (exit w) (stamp j) (Chime.current (seq w) (startTurn w+j))
      (Chime.menu (seq w) (startTurn w+j)) := by
  have p : Oak.Last (exit w) (Recur.flip (tail w) false false) := by
    simpa [Recur.flip] using starts w
  simpa [Recur.flip] using turn p j

theorem heads (w : Word) (j : Nat) :
    let x := exit w
    let t := stamp j
    let k := startTurn w+j
    let i := Chime.date (seq w) k
    let u := Chime.go (Duet.entry w) i
    let v := Chime.go (Duet.entry w) (i+1)
    seen x t ∧ u.tape.head?=some (ask x t) ∧ v.tape.head?=some (query x t 4) ∧
      v.phase.val=u.phase.val+1 ∧ (Chime.target.marked v ↔ query x t 10=true) := by
  obtain ⟨a,b,c,d⟩ := Chime.consecutive (seq w) (startTurn w+j)
  obtain ⟨g,r,p,q⟩ := (paired w j).live
  dsimp only
  rw [r,p,q]
  exact ⟨g,b,d,by rw [Duet.entry];exact c.trans (congrArg (·+1) a.symm),Chime.atOne _ _⟩

theorem allPairs (w : Word) (k : Nat) :
    let a := Chime.current (seq w) k
    let b := Chime.menu (seq w) k
    if k<startTurn w then
      Contacts (run ((Coda.code 1).row w) (period*k+8614)) (-8614) a b ∧
        (Coda.visit w k ↔ Choral.raw ((Coda.code 1).row w) k=true)
    else
      Read (exit w) (stamp (k-startTurn w)) a b ∧
        (Coda.visit w k ↔ query (exit w) (stamp (k-startTurn w)) 10=true) := by
  dsimp only
  split
  · have g : k≤Coda.last w 1 := by unfold startTurn at *;omega
    exact ⟨Coda.live w 1 k g,(Coda.marked w 1 k g).symm⟩
  have q := paired w (k-startTurn w)
  have h := heads w (k-startTurn w)
  dsimp only at h
  rw [Nat.add_sub_of_le (show startTurn w≤k by omega)] at q h
  exact ⟨q,h.2.2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
