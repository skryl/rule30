import Rule30.CompassGrowthCounterRaceImpulseOrders

/-!
Each relation witnesses the physical row, stationary dock,
observer state and program label at instruction boundaries.
The source configuration is used only in the correctness proof.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (Board spot reach quote)
open Rebound (digit)
open Stop (detector)

inductive At : Grid.State → Int → Bool → Int → Row → Prop where
  | enter {l b k} (a : Visit l b l.x l.y k true) :
      At (Grid.root l.x l.y) l.dock true (Grid.east l.x) (l.row 0)
  | beginY {l b m k} (a : Visit l b 0 m k false) :
      At (Grid.beginY m) l.dock false 0 (l.row (l.fast (b.date 0 m+25)))
  | debit {l b x m i k f} (a : Visit l b x m k f) (p : 0<i) (h : i≤m) :
      At (Grid.debit x m i) l.dock f (spot x i) (l.row (test l b m i f))
  | credit {l b x m i k f} (a : Visit l b x m k f) (h : i<m) (d : digit i=2) :
      At (Grid.credit x m i) l.dock f (spot x i+1) (l.row (test l b m i f+1))
  | back {l b x m i k f} (a : Visit l b x m (k+1) f) (h : i≤quote x m) :
      At (Grid.back x m i) l.dock false (reach x m i) (l.row (l.fast (Grid.west b x m i)))
  | refill {l b x m i k f} (a : Visit l b x m (k+1) f) (h : i<quote x m) :
      At (Grid.refill x m i) l.dock false (reach x m i-1) (l.row (l.fast (Grid.west b x m i)+1))
  | stop {o f j x z} (g : detector.eventually z) : At (Grid.stop x) o f j z
  | grow {o f j x z} (g : ¬detector.eventually z) : At (Grid.grow x) o f j z

def Advances (c : Grid.State) (o : Int) (f : Bool) (j : Int) (z : Row) : Prop :=
  ∃k g j',Follows o f c.pc j z g (Grid.single c).pc j' k ∧
    At (Grid.single c) o g j' (run z k) ∧ ∀n<k,¬detector.fires (run z n)

variable {l : Layout} {b : Board} {x m i k t : Nat} {f : Bool}

theorem At.finish {c : Grid.State} {o j : Int} {z : Row} (a : At c o f j z)
    (h : Grid.done c) : detector.eventually z := by
  rw [Grid.live] at h
  cases a with
  | stop g => exact g
  | _ => cases h

theorem Valid.dark (a : Valid l) (e : t+k≤l.alarm) :
    ∀n<k,¬detector.fires (run (l.row t) n) := by
  intro n h;rw [Layout.later];exact a.safe (by omega)

theorem Plan.win (a : Plan l b) (h : b.u≤b.h) (e : t≤l.alarm) :
    detector.eventually (l.row t) := by
  refine ⟨l.alarm-t,?_⟩
  rw [Layout.later,Nat.add_sub_of_le e];exact (a.first (a.same.mp h)).1

theorem Plan.lose (a : Plan l b) (h : b.h<b.u) (t : Nat) :
    ¬detector.eventually (l.row t) :=
  March.later (a.quiet (Nat.lt_of_not_ge (fun g => Nat.not_le_of_lt h (a.same.mpr g)))) _

theorem Visit.turn (a : Visit l b x m (k+1) f) : Grid.Turn b x m k := by
  cases a.ready with | pass p e u => exact ⟨p,e,u⟩

theorem Visit.westBound (a : Visit l b x m k f) (h : i≤quote x m) :
    l.fast (Grid.west b x m i)+1≤l.alarm :=
  a.plan.before (a.ready.room.westBound h)

theorem Visit.atBack (a : Visit l b x m k f) :
    test l b m m f+17=l.fast (Grid.west b x m 0) := by
  rw [a.clock,Grid.westFirst];rfl

theorem Visit.atNext (a : Visit l b x m (k+1) f) :
    l.fast (Grid.west b x m (quote x m))+1=l.fast (b.date 0 (quote x m)+25) := by
  rw [←a.turn.next];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
