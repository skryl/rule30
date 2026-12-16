import Rule30.MovingReelDuoPin

/-!
A moving first decision, any number of further generated rewrites
and a second, stationary decision. The same four detector sites
observe both possible first arrivals and stay silent otherwise.
-/
namespace Rule30.MovingReel.Duo
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (stops)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open Rotor.Front.Pair.Compass.Growth (replace)
open Select (spin)

def earlyAt (j : Nat) := Dual.due (j+1)
def lateAt (m j : Nat) := when j m+26
def initialRead (m j : Nat) (b : Bool) (n : Nat) :=
  run (seed m j b) (Dual.clock n) (Dual.wire (j+1) n)
def chosen (m j : Nat) (b : Bool) :=
  run (seed m j b) (Dual.clock (j+1)) (Rotor.Front.Pair.Compass.Queue.Flare.terminal (Dual.number (j+1)))
def First (x : Row) (k : Nat) := detector.fires (run x k) ∧
  ∀t<k,¬detector.fires (run x t)

theorem separated (m j : Nat) : earlyAt j<when j 0 ∧ when j 0<lateAt m j := by
  have a := Dual.order (room 0 j)
  have g := Dual.order (show slotAt j 0≤slotAt j m by unfold slotAt;omega)
  unfold earlyAt lateAt when Dual.change Dual.due
  omega

theorem increasing (j n : Nat) : when j n<when j (n+1) := by
  have a := Dual.twice (show slotAt j n<slotAt j (n+1) by unfold slotAt;omega)
  have g := Dual.room (slotAt j n)
  unfold when Dual.change
  omega

theorem isolated (m j : Nat) (b : Bool) :
    seed m j (!b)=replace (seed m j b) (13+105*↑(Dual.clock (j+1))) b := by
  rw [seed,seed,Bool.not_not,←Dual.pointAt]
  exact Dual.isolated _ _ _ _

theorem taps (m : Nat) {j n : Nat} (a : n≤j) (b : Bool) :
    let z := run (seed m j b) (Dual.clock n)
    let p := Dual.wire (j+1) n
    z (p-2)=true ∧ z (p-1)=false ∧ z p=(!spin b n) ∧ Rule30.step z (p-1)=spin b n ∧
    (∃w,Bead.At (input m j b) (time m j b n) (digit (!(z p))) (if n=j then 1 else 0) w) := by
  have u := Dual.toggled (Nat.le_trans (show n≤j+1 by omega) (room m j))
    (show n<j+1 by omega) (!b)
  rw [Bead.polarity,Select.opposite] at u
  refine ⟨u.1,u.2.1,u.2.2.1,u.2.2.2,?_⟩
  dsimp only
  rw [seed,u.2.2.1,Bool.not_not]
  exact live a b

theorem terminalRead (m j : Nat) (b : Bool) :
    chosen m j b=spin b j ∧ queue m j b (j+1)=result m (chosen m j b) := by
  have e : chosen m j b=spin b j :=
    (Dual.inputY (room m j) (!b)).trans (Bead.polarity j b)
  exact ⟨e,by rw [e,decision]⟩

variable {m j n : Nat} {b : Bool}

theorem continued (a : chosen m j b=true) (l : n≤m) :
    let v := lateBit m j b n
    queue m j b (j+2+n)=pending (m-n) v ∧
    (∃w,Bead.At (input m j b) (time m j b (j+2+n)) (digit v) (if n=m then 1 else 0) w) ∧
    run (seed m j b) (when j n) 11=decide (n=m) := by
  have h := (terminalRead m j b).1.symm.trans a
  dsimp only
  rw [carries h l]
  refine ⟨later h l,resumed h l,?_⟩
  have f := (Dual.writeX (show slotAt j n≤slotAt j m by unfold slotAt;omega)
    (active (m:=n) h)).1
  exact f.trans (decide_eq_decide.mpr (by unfold slotAt;omega))

theorem correct (m j : Nat) (b : Bool) :
    detector.eventually (seed m j b) ↔ stops (input m j b) := by
  rw [seed,Dual.verdict,and_iff_right (room m j),Bead.polarity,output,outcome]

theorem earlyHit (a : chosen m j b=false) : First (seed m j b) (earlyAt j) :=
  Dual.wins (room m j) ((Bead.polarity j b).trans ((terminalRead _ _ _).1.symm.trans a))

theorem lastRead (a : chosen m j b=true) :
    run (seed m j b) (when j m) 13=spin false m ∧
    (detector.eventually (seed m j b) ↔ run (seed m j b) (when j m) 13=false) := by
  have h := (terminalRead m j b).1.symm.trans a
  have e := (Dual.installed (active (m:=m) h)).2.trans (output j m)
  refine ⟨e,?_⟩
  rw [correct,outcome,h,seed,when,e]
  simp

theorem lateHit (a : chosen m j b=true) (v : run (seed m j b) (when j m) 13=false) :
    First (seed m j b) (lateAt m j) :=
  Dual.later (active ((terminalRead m j b).1.symm.trans a))
    ((output j m).trans ((lastRead a).1.symm.trans v))

theorem dark (a : chosen m j b=true) (v : run (seed m j b) (when j m) 13=true) :
    ¬detector.eventually (seed m j b) := by rw [(lastRead a).2,v];decide

theorem forceLater (m j : Nat) (b : Bool) :
    detector.eventually (Dual.press (j+1) true (seed m j b)) ↔ spin false m=false := by
  rw [seed,(Dual.forceHigh (room m j) (!b)).1,output]

theorem forceBoth (m j : Nat) (b v : Bool) :
    let z := Dual.press (j+1) true (seed m j b)
    let k := Dual.xTime (slotAt j m)-Dual.clock (j+1)
    detector.eventually (replace (run z k) 12 v) ↔ v=true :=
  (Dual.twiceEdited (room m j) (!b) v).2.1

end Rule30.MovingReel.Duo
