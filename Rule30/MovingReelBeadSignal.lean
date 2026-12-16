import Rule30.MovingReelBeadCut

/-!
The physical depths are one larger, and the selector is low for
source digit 1. The last complement writes the generated 3 or 4.
It is carried through 25 identities and supplies the release socket.
-/
namespace Rule30.MovingReel.Bead
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (stops)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates hiding stops input wire
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open Rotor.Front.Pair.Compass.Growth (replace)

def seed (i j : Nat) (b : Bool) := board (i+1) (j+1) (!b)
def arm (j n : Nat) := wire (j+1) n
def readAt (i j : Nat) (b : Bool) (n : Nat) := run (seed i j b) (clock n) (arm j n)
def due (j : Nat) := 5434*(j+2)+26

theorem issue (j : Nat) : due j=Race.due (scale (j+1)) := by
  unfold due Race.due scale
  omega

theorem polarity (j : Nat) (b : Bool) : spin (!b) (j+1)=spin b j := by
  rw [spin,opposite,Bool.not_not]

theorem correct (i j : Nat) (b : Bool) :
    detector.eventually (seed i j b) ↔ stops (input i j b) := by
  rw [seed,Race.Select.verdict,polarity,Nat.succ_le_succ_iff,verdict]

theorem first {i j : Nat} {b : Bool} (h : stops (input i j b)) :
    detector.fires (run (seed i j b) (due j)) ∧
      ∀k<due j,¬detector.fires (run (seed i j b) k) := by
  rw [issue]
  obtain ⟨a,g⟩ := (verdict i j b).mp h
  exact wins (b:=!b) (Nat.succ_le_succ a) ((polarity j b).trans g)

theorem isolated (i j : Nat) (b : Bool) :
    seed i j (!b)=replace (seed i j b) (arm j 0+26) b := by
  rw [seed,seed,Bool.not_not,arm,wire,show clock 0=26 by rfl,show (↑(26:Nat):Int)=26 by rfl,
    Int.sub_add_cancel]
  exact Race.Select.isolated _ _ _ _

theorem tap {i j n : Nat} (a : n≤i) (g : n≤j) (b : Bool) :
    let p := arm j n
    let z := run (seed i j b) (clock n)
    z (p-2)=true ∧ z (p-1)=false ∧ z p=(!spin b n) ∧
    Rule30.step z (p-1)=spin b n := by
  have f := toggled (x:=i+1) (y:=j+1) (i:=n) (by omega) (by omega) (!b)
  rw [polarity,opposite] at f
  exact f

theorem actual {i j n : Nat} (a : n≤i) (g : n≤j) (b : Bool) :
    let v := !(readAt i j b n)
    At (input i j b) (beginAt i j b n) (datum v)
      (phaseAt (j-n)) (after (i-n) (j-n)) := by
  have e : readAt i j b n=(!spin b n) := (tap a g b).2.2.1
  dsimp only
  rw [e,Bool.not_not]
  exact selected a g b

theorem sent {i j : Nat} (h : j≤i) (b : Bool) :
    let p := arm j j
    let u := run (seed i j b) (clock j+1) (p-1)
    let v := readAt i j b (j+1)
    u=v ∧ put 2 (datum (!(readAt i j b j)))=[endDigit u] ∧
    queue i j b (j+1)=residue (i-j) v ∧
    (let s := send 0 (beforeRead (i-j))
     At (input i j b) (beginAt i j b (j+1)) (endDigit v) s.write s.ones) ∧
    (detector.eventually (seed i j b) ↔ v=false) := by
  have a : run (seed i j b) (clock j+1) (arm j j-1)=spin b j :=
    (tap h (Nat.le_refl _) b).2.2.2
  have z : readAt i j b j=(!spin b j) := (tap h (Nat.le_refl _) b).2.2.1
  have k : readAt i j b (j+1)=spin b j :=
    (carry (Nat.succ_le_succ h) (Nat.le_refl _) (!b)).trans (polarity _ _)
  dsimp only
  rw [a,k,z,Bool.not_not,correct,verdict,and_iff_right h]
  exact ⟨rfl,emit _,emitted h b,reread h b,Iff.rfl⟩

end Rule30.MovingReel.Bead
