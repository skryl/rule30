import Rule30.CompassGrowthCounterRaceGate

/-!
The sole change at the current raw debit creates a front
of the already-paid length. The lower timer can be arbitrary
outside the western margin.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
open Grid (Board Room spot)
open Rebound (scan pin digit)
open Stop (detector)

def original (b : Board) (m r : Nat) := b.atTick (Grid.check b 0 m r)
def replacement (b : Board) (m r : Nat) := Rebound.cut (original b m r) r
def altered (b : Board) (m r t : Nat) :=
  if t<Grid.check b 0 m r then b.atTick t
  else run (replacement b m r) (t-Grid.check b 0 m r)

def due (b : Board) (m r : Nat) := b.date 0 m+Rebound.limit r
structure Window (b : Board) (m r : Nat) : Prop where
  room : Room b 0 m
  positive : 0<r
  earlier : r<m
  margin : b.u+r≤b.h+m

variable {b : Board} {m r : Nat}

theorem spotPin (r : Nat) : spot 0 r+29=pin r := by
  rw [spot,show Grid.east 0=0 by rfl,Int.zero_add,Rebound.outPin]

theorem Window.wave (a : Window b m r) : Shadow r (scan r) (replacement b m r) := by
  have g := a.margin
  have h := a.room.bound
  refine ⟨by unfold scan Rebound.limit;omega,_,
    (a.room.front (scan r)).cut a.earlier,?_⟩
  intro j l
  by_cases e : j=pin r
  · simp [replacement,Rebound.cut,Growth.replace,e]
  rw [replacement,Rebound.cut,Rebound.cut,Growth.replace,Growth.replace,
    if_neg e,if_neg e,original,Grid.Board.atTick,Grid.Board.initial,March.physical,
    Grid.slab,show Grid.east 0=0 by rfl,Int.zero_add]
  exact above _ _ _ (by
    unfold Grid.check Grid.Board.date right change
    unfold Edge Rebound.limit at l;omega)

theorem Window.first (a : Window b m r) :
    detector.fires (altered b m r (due b m r)) ∧
    ∀t<due b m r,¬detector.fires (altered b m r t) := by
  have p := a.wave.time
  have e : Grid.check b 0 m r≤due b m r := by unfold Grid.check due;omega
  have g := a.room.eastBound (Nat.le_of_lt a.earlier)
  constructor
  · rw [altered,if_neg (by omega),show due b m r-Grid.check b 0 m r=Rebound.limit r-scan r by
        unfold Grid.check due;omega]
    exact a.wave.alarm.1
  intro t l
  rw [altered]
  split
  · exact Board.quiet (by omega)
  exact a.wave.alarm.2 _ (by unfold Grid.check due at *;omega)

structure Flip (z w : Row) (r : Nat) : Prop where
  old : z (pin r)=false
  new : w (pin r)=true
  only : ∀j,j≠pin r → w j=z j
  write : step z (pin r+1)=true
  cancel : step w (pin r+1)=false
  advance : (Grid.issue (.debit 0) (spot 0 r) z).pc=.debit 1
  turn : (Grid.issue (.debit 0) (spot 0 r) w).pc=.back

theorem Window.flip (a : Window b m r) : Flip (original b m r) (replacement b m r) r := by
  have v : original b m r (pin r)=false := by
    rw [←spotPin,original,Grid.check,a.room.test (Nat.le_of_lt a.earlier),
      decide_eq_false (Nat.ne_of_lt a.earlier)]
  have w : step (original b m r) (pin r+1)=true := by
    rw [←spotPin,show spot 0 r+29+1=spot 0 r+1+29 by omega,original,
        show step (b.atTick (Grid.check b 0 m r))=b.atTick (Grid.check b 0 m r+1) from rfl]
    exact a.room.written a.earlier
  have u : replacement b m r (pin r)=true := by simp [replacement,Rebound.cut,Growth.replace]
  refine ⟨v,u,fun _ l => if_neg l,w,?_,?_,?_⟩
  · rw [step,Int.add_sub_cancel,u]
    rw [step,Int.add_sub_cancel,v] at w
    simp only [replacement,Rebound.cut,Growth.replace,if_neg (show pin r+1≠pin r by omega),
      if_neg (show pin r+1+1≠pin r by omega)]
    simp [localRule] at w ⊢
    intro h
    simpa [h] using w
  · rw [Grid.issue,spotPin,v];rfl
  rw [Grid.issue,spotPin,u];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
