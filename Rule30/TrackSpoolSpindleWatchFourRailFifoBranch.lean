import Rule30.TrackSpoolSpindleWatchFourRailFifoTag

/-!
The two-rule program [01, ε] alternates 1 and 01 forever. Editing
the literal second bit of any generated 01 produces 00, then 0,
then the absorbing empty state. The first bit and the full flag
are unchanged at the intervention.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
open Ruler (frame)
set_option maxRecDepth 6800
set_option maxHeartbeats 6500000

def two : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [false,true] else []⟩
def change (z : Row) (j : Int) := HiddenTile.Cascade.set z (j+13) false
def after : Nat → Q
  | 0 => 3
  | 1 => 1
  | _ => 0

theorem edit {z : Row} {j : Int} (h : Port z j 4) :
    z (j+9)=false ∧ z (j+13)=true ∧ z (j+12)=false ∧
    change z j (j+9)=false ∧ change z j (j+13)=false ∧ change z j (j+12)=false ∧
    (∀u,u≠j+13 → change z j u=z u) ∧ Port (change z j) j 3 := by
  have a := HiddenTile.Cascade.edit h 13 false
  rw [show HiddenTile.Cascade.change (word 4) 13 false=word 3 by decide] at a
  have g : Port (change z j) j 3 := a
  exact ⟨h.read.1,h.read.2.1,h.read.2.2.1.mpr rfl,g.read.1,g.read.2.1,g.read.2.2.1.mpr rfl,
    fun u l => by rw [change,HiddenTile.Cascade.set,if_neg l],g⟩

theorem alternates (n : Nat) :
    source two [true] (2*n)=⟨⟨0,by decide⟩,[true]⟩ ∧
    source two [true] (2*n+1)=⟨⟨1,by decide⟩,[false,true]⟩ := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have t : source two [true] (2*(n+1))=⟨⟨0,by decide⟩,[true]⟩ := by
      rw [show 2*(n+1)=2*n+1+1 by omega,sourceStep,ih.2]
      rfl
    rw [sourceStep,t]
    exact ⟨rfl,rfl⟩

theorem safe (n : Nat) : Fits two [true] n := by
  intro k _
  rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with h|h
  · rw [h,(alternates _).1];decide
  rw [h,(alternates _).2];decide

theorem live (n : Nat) :
    let x := row two [true]
    Active (frame x (date two (2*n))) (baseAt two (2*n)) (clock two) (2*n) 2 ∧
    Active (frame x (date two (2*n+1))) (baseAt two (2*n+1)) (clock two) (2*n+1) 4 := by
  have a := (physical (safe (2*n))).1
  have b := (physical (safe (2*n+1))).1
  rw [(alternates n).1] at a
  rw [(alternates n).2] at b
  exact ⟨a,b⟩

theorem decline (p : CTS.Program) (i k : Nat) : stateAt (clock p) i 3 k=after k := by
  cases k with
  | zero => rfl
  | succ k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stateAt,ih]
      cases k <;> rfl

theorem branch (n : Nat) :
    let i := 2*n+1
    let z := frame (row two [true]) (date two i)
    let j := baseAt two i
    z (j+13)=true ∧ change z j (j+13)=false ∧ (∀u,u≠j+13 → change z j u=z u) ∧
    ∀k, let y := frame (change z j) (elapsed (clock two) i k)
        let r := j-↑(drift (clock two) i k)
        Active y r (clock two) (i+k) (after k) ∧ (empty y r ↔ 2≤k) := by
  have h := (live n).2
  obtain ⟨_,a,_,_,b,_,p,g⟩ := edit h.1
  refine ⟨a,b,p,?_⟩
  have s : Active (change (frame (row two [true]) (date two (2*n+1))) (baseAt two (2*n+1)))
      (baseAt two (2*n+1)) (clock two) (2*n+1) 3 := by
    refine ⟨g,?_⟩
    intro t
    rw [change,HiddenTile.Cascade.set,if_neg (by omega)]
    exact h.2 t
  intro k
  have u := s.run k
  rw [decline] at u
  refine ⟨u,u.1.read.2.2.2.trans ?_⟩
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k => exact iff_of_true rfl (by omega)

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
