import Rule30.CompassQueueFlareNorRead

/-! Source, moving clock, generated NOR and stationary detector.
The direct board is sound for every input. Completeness concerns
the specified class and does not extend to all tapes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
open CTS (next)
open Pulse (Word)
open Back (ahead)
open Port (Pin pairLow Rest)

theorem sound (n : Nat) (w : Word) (e : rings (board n w)) :
    target.marked (next (start w)) := by
  rw [verdict] at e
  match w with
  | [] | [_] => cases e
  | b::c::v =>
    change [b,c]=[true,true] at e
    cases e
    exact ⟨rfl,rfl⟩

theorem safe (n : Nat) (w : Word)
    (e : ¬Halts next target.marked (start w)) : ¬rings (board n w) :=
  fun g => e ⟨1,sound n w g⟩

theorem missed :
    Halts next target.marked (start [false,true]) ∧ ¬rings (code.row [false,true]) := by
  rw [direct _ (by decide)]
  exact ⟨⟨1,rfl,rfl⟩,silent 0 (by decide)⟩

def contact (m : Nat) (b : Bool) (j : Nat) :=
  run (code.row (tape m b)) (depth m+(11*j+10))

theorem atContact (m : Nat) (b : Bool) (j : Nat) (e : b=true → j≤8) :
    let a := ahead (depth m)
    let z := contact m b j
    Pin z a ∧ z (a+8)=(!b || decide (j<2)) ∧ z (a+9)=(!b || decide (j<8)) := by
  dsimp only [contact]
  rw [run_add,arrived]
  cases b
  · exact vetoed _ (by intro k;cases k) _
  exact driven _ rfl (e rfl)

theorem simultaneous (m : Nat) (b : Bool) (j : Nat) (e : b=true → j≤8) :
    pairLow (contact m b j) (ahead (depth m)) ↔ b=true ∧ j=8 := by
  have g := atContact m b j e
  dsimp only at g
  rw [pairLow,g.2.1,g.2.2]
  cases b <;> simp at * <;> omega

theorem free (m : Nat) (b : Bool) (j : Nat) (e : b=true → j≤8) (y : Row)
    (k : ∀ i<ahead (depth m)+8,y i=contact m b j i) :
    let a := ahead (depth m)
    (first y (30+208*depth m) ↔ pairLow y a) ∧
    (¬pairLow y a → Rest (Rule30.step y) a ∧
      ∀ u,first y u → 41+208*depth m≤u) := by
  have g := (atContact m b j e).1.fresh k
  dsimp only [ahead] at g ⊢
  rw [show 208*depth m=26*(8*depth m) by omega]
  exact ⟨g.response,fun v => ⟨g.rest v,g.deferred v⟩⟩

theorem generatedContact (m : Nat) (b : Bool) :
    let x := code.row (tape m b)
    let c := orbit m b
    let a := ahead (depth m)
    let z := contact m b 8
    c.State (atStep (tape m b) (depth m+1)) 1 ∧
    (c.Mark 4 1 (c.row 1) ↔ run x (depth m+2) (a+20)=false) ∧
    (pairLow z a ↔ c.Mark 4 1 (c.row 1)) ∧
    (rings x ↔ pairLow z a) := by
  have g := atTap m b
  dsimp only at g ⊢
  rw [simultaneous m b 8 (by simp),g.2.2.2.1,g.2.2.2.2,
    show ahead (depth m)+20=29+104*↑(depth m) by unfold ahead site;omega,g.2.2.1]
  refine ⟨?_,by simp,by simp,by simp⟩
  rw [atStep,oneMore]
  change (orbit m b).State (next (atStep (tape m b) (depth m))) 1
  rw [(arrival m b).1]
  exact (promoted _ _).2.1

theorem unbounded (m : Nat) :
    (∀ b, (tape m b).length=depth m+1 ∧
      (∀ i≤m,Writes (atStep (tape m b) (4*i+6))) ∧
      (∀ u≤depth m, Active (atStep (tape m b) u)) ∧
      (∀ j<8, ¬pairLow (contact m b j) (ahead (depth m)))) ∧
    target.marked (atStep (tape m true) (depth m+1)) ∧
    first (code.row (tape m true)) (128+209*depth m) ∧
    (∀ i,Writes (state m (4*i+2))) ∧
    (∀ u,Active (atStep (tape m false) u)) ∧
    ¬rings (code.row (tape m false)) := by
  refine ⟨?_,(generated m).2.1,firstHit m,forever m,endless m,suppressed m⟩
  intro b
  refine ⟨length m b,writes m b,?_,?_⟩
  · cases b
    · exact fun u _ => endless _ _
    exact (generated m).1
  intro j h
  rw [simultaneous _ _ _ (by omega)]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
